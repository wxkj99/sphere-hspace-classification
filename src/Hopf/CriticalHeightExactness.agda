module Hopf.CriticalHeightExactness where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed using (typ; pt)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-zero; +-assoc)
open import Cubical.Data.Nat.Order
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected using
  (isConnected; isConnectedFun; isConnectedFun≤; isConnectedPath)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.ActionLaws using (zeroH)
import Hopf.PrimaryFiber as S
import Hopf.CriticalHeightDetection as Height
import Hopf.FiberComparison as Comparison
import Hopf.FiberExactness as Exactness

private
  room : ∀ a b → a ≡ 2 + (b + b)
    → suc (suc ((a + b) + b)) ≤ suc (a + a)
  room a b path = subst (λ a → suc (suc ((a + b) + b)) ≤ suc (a + a))
    (sym path) (1 , solveℕ!)

module At (j : ℕ) (large : 2 ≤ j) where
  module H = Height.At j large
  open H using (m; n; h; h₂; positive)
  module M = H.M
  module Cmp = Comparison.Comparison M.Base M.Column M.primary
  degree = n + h₂

  private
    weight-bound : (l : ℕ) → suc m ≤ m + pow2 l
    weight-bound l = subst (_≤ m + pow2 l) (+-suc m 0 ∙ cong suc (+-zero m))
      (≤-+-≤ ≤-refl (pow2-positive l))

    ordinary-connected : isConnected (suc (suc m)) (S.B j m)
    ordinary-connected = Comparison.finite-target-connected (suc (suc m)) j _
      (λ l → Comparison.lower-connectivity (suc-≤-suc (weight-bound l))
        (isConnectedEM {G' = ℤ/2} (m + pow2 l)))

    extra-connected : isConnected (suc (suc m)) (S.K ((m + h₂) + h))
    extra-connected = Comparison.lower-connectivity
      (suc-≤-suc (≤-trans (weight-bound (suc j)) ≤SumLeft))
      (isConnectedEM {G' = ℤ/2} ((m + h₂) + h))

    m-shape : m ≡ 2 + (h₂ + h₂)
    m-shape = cong ((2 + h₂) +_) (double-as-sum h) ∙ sym (+-assoc 2 h₂ h₂)

  opaque
    column-connected : isConnected (suc (suc m)) (typ M.Column)
    column-connected = isOfHLevelRetractFromIso 0 (Tr.truncOfProdIso (suc (suc m)))
      (isOfHLevel× 0 ordinary-connected extra-connected)

  opaque
    comparison-connected : isConnectedFun (suc (m + m)) Cmp.compare
    comparison-connected = Cmp.connectivity (suc m) m
      (isConnectedPath (suc m) column-connected (pt M.Column) (pt M.Column))
      (isConnectedPath m (isConnectedEM {G' = ℤ/2} m) _ _)
      (Comparison.lower-connectivity (suc-≤-suc positive) (isConnectedEM {G' = ℤ/2} m))

  opaque
    exact : (η : S.H degree (typ M.ExtendedFiber))
      → S.pull degree (include M.primary) η ≡ zeroH degree
      → PT.∥ Σ[ θ ∈ S.H degree (S.K m) ] (S.pull degree fst θ ≡ η) ∥₁
    exact = Exactness.kernel→image degree (include M.primary) Cmp.compare
      (isConnectedFun≤ (suc (suc degree)) (suc (m + m)) Cmp.compare
        (room m h₂ m-shape) comparison-connected)
