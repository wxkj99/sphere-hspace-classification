{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialGrid where

-- The bounded theorem's InitialCoordinates is now instantiated for the
-- actual Borel initial page and actual H^p(base;H^q(fibre)) coefficient
-- cohomology, with its specified coefficient-insertion comparison.
-- q>Q is an unused zero extension of the map only; all modules keep
-- their actual meanings.  C_(Q+1) and its incoming/outgoing neighbours
-- use q<=Q, including all necessary total-degree Q+2 outgoing guards.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (trivGroupHom)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognition using (K; χ)
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionBorelGradedHomology as GradedHomology
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelCountdown as Pages
import Hopf.StableRecognitionBorelActualPool as Actual
import Hopf.StableRecognitionBorelInitialComparison as Initial
import Hopf.StableRecognitionBorelInitialNormalization as Normalization
import Hopf.StableRecognitionBorelZeroRecognition as ZeroRecognition
import Hopf.StableRecognitionFiniteComparisonBounds as Bounds
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded

-- Decide the height before instantiating any large concrete group.
-- This also keeps the harmless extension outside the used region explicit.
module Extend {ℓ : Level} (Q : ℕ) (Family : ℕ → Type ℓ)
  (inside : (q : ℕ) → q ≤ Q → Family q) (outside : (q : ℕ) → Family q) where
  value : (q : ℕ) → Family q
  value q with ≤Dec q Q
  ... | yes bound = inside q bound
  ... | no _ = outside q

  bounded : (q : ℕ) (bound : q ≤ Q) → value q ≡ inside q bound
  bounded q bound with ≤Dec q Q
  ... | yes witness = cong (inside q) (isProp≤ witness bound)
  ... | no impossible = Empty.rec (impossible bound)

module At (m : ℕ) (positive : 0 < m) (Q : ℕ)
  (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q)) where
  module A = Actual.At m positive Q
  module G = Grid.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing
  module B = Bounded.Bounded {ℓ = ℓ-zero} Integral.ℤRing
  module Cell (p q : ℕ) (bound : q ≤ Q) = Initial.AnyDegree m positive Q p q bound (recognized q bound)
  module N (p : ℕ) = Normalization.At m positive Q p (recognized 0 zero-≤)

  Basis : ℕ → ℕ → Type
  Basis p q = Graded.At.C.Basis 1 (Pages.labels 1 A.B.pool) p q

  source : G.Grid
  source p q = GradedHomology.freeModule (Basis p q)

  target : G.Grid
  target p q = Integral.integral (E.coHomGr p (E.coHomGr q ℤ/2 (K m)) (K (suc m)))

  module Extension (p : ℕ) = Extend Q
    (λ q → AbGroupHom (freeGroup (Basis p q))
      (E.coHomGr p (E.coHomGr q ℤ/2 (K m)) (K (suc m))))
    (λ q bound → Cell.comparison-hom p q bound) (λ q → trivGroupHom)

  group-map : (p q : ℕ)
    → AbGroupHom (freeGroup (Basis p q)) (E.coHomGr p (E.coHomGr q ℤ/2 (K m)) (K (suc m)))
  group-map = Extension.value

  map : G.GridMap source target
  map p q = Integral.linear (group-map p q)

  map-bounded : (p q : ℕ) (bound : q ≤ Q) (v : fst (source p q))
    → fst (map p q) v ≡ Cell.comparison p q bound v
  map-bounded p q bound v = cong (λ f → fst f v) (Extension.bounded p q bound)

  comparison : G.Comparison
  G.Comparison.source comparison = source
  G.Comparison.target comparison = target
  G.Comparison.map comparison = map

  initial-coordinates : B.InitialCoordinates (suc Q) comparison
  B.InitialCoordinates.rank initial-coordinates q height = Cell.F.C.number 0 q (pred-≤-pred height)
  B.InitialCoordinates.source-coordinates initial-coordinates p q total height =
    Cell.Source.coordinates p q (pred-≤-pred height)
  B.InitialCoordinates.target-coordinates initial-coordinates p q total height =
    N.Degree.target-bottom-coordinates p q (pred-≤-pred height) (recognized q (pred-≤-pred height))
  B.InitialCoordinates.comparison-formula initial-coordinates p q total height v =
    funExt (λ i → map-bounded p 0 zero-≤ (fst (Cell.Source.coordinates p q bound) v i))
    ∙ N.Degree.comparison-formula p q bound (recognized q bound) v
    ∙ cong (fst (N.Degree.target-bottom-coordinates p q bound (recognized q bound)))
      (sym (map-bounded p q bound v))
    where
    bound : q ≤ Q
    bound = pred-≤-pred height

  -- The finite comparison never asks the unused high-q extension to
  -- describe an actual adjacent arrow in its retained region.
  incoming-height : (s a p q : ℕ) → a + suc (suc s) ≡ p
    → p + q ≤ suc Q → q + suc s ≤ Q
  incoming-height s a p q position total = ≤-+-transˡ (pred-≤-pred
    (subst (_≤ suc Q) (sym (Bounds.incoming-total a s q ∙ cong (_+ q) position)) total))

  outgoing-height : (s b q : ℕ) → b + suc s ≡ q → q ≤ Q → b ≤ Q
  outgoing-height s b q position height = ≤-trans
    (subst (b ≤_) position ≤SumLeft) height

  module Zero where
    module C = Cell 0 0 zero-≤
    module Z = ZeroRecognition.At (suc m) (suc-≤-suc zero-≤)
    module V = C.B.A.Degree 0 zero-≤

    opaque
      evaluation-equivalence : isEquiv C.B.V.evaluate
      evaluation-equivalence = subst isEquiv (sym (funExt V.triangle))
        (snd (compEquiv (isoToEquiv V.bottom-sum-iso) (χ (suc m) 0 , Z.recognition)))

      comparison-equivalence : isEquiv C.comparison
      comparison-equivalence = subst isEquiv (sym (funExt aligned))
        (snd (compEquiv (C.B.V.evaluate , evaluation-equivalence)
          (isoToEquiv (invIso (fst (N.N.normalization 0))))))
        where
        aligned : ∀ v → C.comparison v
          ≡ Iso.inv (fst (N.N.normalization 0)) (C.B.V.evaluate v)
        aligned v = sym (Iso.ret (fst (N.N.normalization 0)) (C.comparison v))
          ∙ cong (Iso.inv (fst (N.N.normalization 0))) (N.bottom-normalization 0 v)

  zero-equivalence : isEquiv (fst (map 0 0))
  zero-equivalence = subst isEquiv (sym (funExt (map-bounded 0 0 zero-≤))) Zero.comparison-equivalence
