module Hopf.CriticalHeightInput where

open import Cubical.Foundations.Prelude hiding (Lift; lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; false; if_then_else_)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.CycleModule using (NormalizedFamily)
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.HeightCycleParity using (choose-sym)
open import Hopf.DetectorCartan using (even-row)
open import Hopf.SquareStability using (sqClass)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.LoopingAction using (Gr; tag; tag-cast)
open import Hopf.CriticalSuspensionAction using (square; suspend; sigma-square; sigma-zero)
import Hopf.SuspendedDetectorPolynomial as Polynomial
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalExtendedLift as Extended

private
  module Poly = Polynomial.FromRow even-row
  d = doubleℕ
  degree : ∀ a b → d a + d b ≡ d (a + b)
  degree zero b = refl
  degree (suc a) b = cong (2 +_) (degree a b)
  IsZero : ∀ {X : Type} → Gr X → Type
  IsZero (n , a) = a ≡ zeroH n

-- Square commutes with the actual iterated suspension maps. Keeping the
-- degree in the equality avoids imposing an arithmetic proof convention.
suspend-killed : ∀ t n r → 1 ≤ n → r ≤ n → (a : Core.H n Core.P)
  → sqClass n r a ≡ zeroH (n + r)
  → sqClass (t + n) r (Core.σ t n a) ≡ zeroH ((t + n) + r)
suspend-killed t n r positive le a killed = subst IsZero
  (sym (sigma-square t n r positive le a))
  (cong (Core.σ t (n + r)) killed ∙ sigma-zero t (n + r))

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  h = pow2 j
  h₂ = pow2 (suc j)

  private
    positive : ∀ k → 1 ≤ d (pow2 k)
    positive k = subst (1 ≤_) (sym (double-as-sum (pow2 k)))
      (≤-trans (pow2-positive k) ≤SumLeft)

  -- The top even square doubles the polynomial exponent. This is an
  -- evaluated Cartan row, not a secondary-operation assumption.
  top-square : square h₂ (tag (d h) (Core.yPow h)) ≡ tag (d h₂) (Core.yPow h₂)
  top-square = cong (λ r → square r (tag (d h) (Core.yPow h))) (sym (double-as-sum h))
    ∙ sym (tag-cast (degree h h) (sqClass (d h) (d h) (Core.yPow h)))
    ∙ cong (tag (d h₂)) (even-row h h ≤-refl (degree h h)
      ∙ cong (λ b → if b then Core.yPow h₂ else zeroH (d h₂)) (sym (choose-sym 0 h)))

  suspended-top : ∀ t → square h₂ (suspend t (tag (d h) (Core.yPow h)))
    ≡ suspend t (tag (d h₂) (Core.yPow h₂))
  suspended-top t = sigma-square t (d h) h₂ (positive j)
      (subst (h₂ ≤_) (sym (double-as-sum h)) ≤-refl) (Core.yPow h)
    ∙ cong (suspend t) top-square

  module AtSuspension (t : ℕ) where
    m = t + d h
    module Lift = Extended.At j large Z m (Core.SuspP t)

    input : Core.H m (Core.SuspP t)
    input = Core.σ t (d h) (Core.yPow h)

    small : (l : ℕ) → l ≤ j → sqClass m (pow2 l) input ≡ zeroH (m + pow2 l)
    small l le = suspend-killed t (d h) (pow2 l) (positive j)
      (≤-trans (pow2-mono le) (subst (h ≤_) (sym (double-as-sum h)) ≤SumLeft))
      (Core.yPow h) (Poly.primary j l le)

    extra : sqClass (m + h₂) h (sqClass m h₂ input) ≡ zeroH ((m + h₂) + h)
    extra = subst IsZero (sym (cong (square h) (suspended-top t)))
      (suspend-killed t (d h₂) h (positive (suc j))
        (≤-trans (pow2-mono {j} {suc j} ≤-sucℕ) (subst (h₂ ≤_) (sym (double-as-sum h₂)) ≤SumLeft))
        (Core.yPow h₂) (Poly.primary (suc j) j ≤-sucℕ))

    vanishing : Lift.Vanishing input
    vanishing = small , extra

    lifting : PT.∥ Lift.Lift input ∥₁
    lifting = Lift.lift input vanishing
