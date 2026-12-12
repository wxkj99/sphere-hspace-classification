{-# OPTIONS --safe --lossy-unification #-}
module Hopf.BoundedKunnethHomotopy where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivFromIsContr)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open Cubical.Data.Nat.PlusBis using (_+'_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π'; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (hLevelEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.HITs.Sn using (S₊; S₊∙; sphereConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Hopf.BoundedKunnethEvaluation using (K)
open import Hopf.BoundedKunnethConnectivity using (pointed-maps-truncated)
open import Hopf.BoundedKunnethWhitehead using (finite-whitehead)
open import Hopf.BoundedKunnethHomotopyGroups
import Hopf.BoundedKunnethCoordinates as C
import Hopf.BoundedKunnethCover as Cover

-- Only sphere tests in the nonzero coordinate range remain. The
-- connected cover preserves these sphere maps, while connectivity and
-- truncation settle every homotopy group outside this range.
module At (B : Pointed₀) (N a b d count : ℕ) (positive : 1 ≤ a)
  (connectedB : isConnected (suc b) (typ B))
  (total : N ≡ (a + b) + d)
  (left right : Fin count → ℕ)
  (grade : ∀ i → left i +' right i ≡ N)
  (lower : ∀ i → a ≤ left i) (upper : ∀ i → left i ≤ a + d)
  (β : (i : Fin count) → B →∙ K (right i)) where
  module M = C.Model B N a count left right grade lower β
  n = suc (suc (a + d))

  SphereTests : Type
  SphereTests = (k : ℕ) → a ≤ suc k → suc k ≤ a + d
    → isEquiv (ST.map {A = S₊∙ (suc k) →∙ M.Coordinates} (M.cup-model ∘∙_))

  source-truncated : isOfHLevel n (typ M.Coordinates)
  source-truncated = isOfHLevelΠ n λ i →
    raise (suc-≤-suc (suc-≤-suc (upper i))) (hLevelEM ℤ/2 (left i))

  mapping-truncated : isOfHLevel n (typ M.Y)
  mapping-truncated = pointed-maps-truncated n b B (K N) connectedB
    (subst (λ k → isOfHLevel k (typ (K N))) (sym degree) (hLevelEM ℤ/2 N))
    where
    rearrange : n + b ≡ suc (suc ((a + b) + d))
    rearrange = solveℕ!
    degree : n + b ≡ suc (suc N)
    degree = rearrange ∙ cong (λ k → suc (suc k)) (sym total)

  cover-truncated : isOfHLevel n M.Z.Space
  cover-truncated = isOfHLevelΣ n mapping-truncated λ y → isOfHLevelPath' n
    (raise (suc-≤-suc bound) (Tr.isOfHLevelTrunc (suc a))) _ _
    where
    bound : a ≤ n
    bound = ≤-trans (≤SumLeft {n = a} {k = d}) (≤SumRight {n = a + d} {k = 2})

  middle : SphereTests → (k : ℕ) → a ≤ suc k → suc k ≤ a + d
    → isEquiv (πHom k M.comparison .fst)
  middle tests k lo hi = sphere-to-loop k M.comparison
    (lCancelIsEquiv project lifted
      (subst isEquiv (sym composite) (tests k lo hi))
      (isoToIsEquiv (ST.setTruncIso S.mapping)))
    where
    module S = Cover.Lift a (S₊∙ (suc k)) M.Y
      (weaken (suc-≤-suc lo) (sphereConnected (suc k)))
    project : π' (suc k) M.Z.space → π' (suc k) M.Y
    project = ST.map (M.Z.projection ∘∙_)
    lifted : π' (suc k) M.Coordinates → π' (suc k) M.Z.space
    lifted = ST.map (M.comparison ∘∙_)
    composite : project ∘ lifted ≡ ST.map (M.cup-model ∘∙_)
    composite = funExt (ST.elim (λ _ → ST.isSetPathImplicit) λ g →
      cong ST.∣_∣₂ (sym (∘∙-assoc M.Z.projection M.comparison g)
        ∙ cong (_∘∙ g) M.comparison-projects))

  groups : SphereTests → (k : ℕ) → isEquiv (πHom k M.comparison .fst)
  groups tests k with splitℕ-≤ a (suc k)
  ... | inr lo = isEquivFromIsContr _
    (below a k M.Coordinates M.connected lo)
    (below a k M.Z.space M.Z.connected lo)
  ... | inl lo with splitℕ-≤ (suc k) (a + d)
  ... | inl hi = middle tests k lo hi
  ... | inr hi = isEquivFromIsContr _
    (above (a + d) k M.Coordinates source-truncated hi)
    (above (a + d) k M.Z.space cover-truncated hi)

  compare : SphereTests → M.Comparison
  compare tests = finite-whitehead n M.Coordinates M.Z.space
    source-truncated cover-truncated
    (weaken (suc-≤-suc positive) M.connected)
    (weaken (suc-≤-suc positive) M.Z.connected) (M.comparison .fst)
    (λ k _ → image-basepoint k M.comparison (groups tests k))
