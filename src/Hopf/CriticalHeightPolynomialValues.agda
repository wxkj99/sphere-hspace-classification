{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightPolynomialValues where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; +-comm; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; false; if_then_else_)
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.DetectorCartan using (even-row)
open import Hopf.DetectorParity using (power-interior; power-low-columns; choose-diagonal; detector-critical)
open import Hopf.HeightCycleParity using (choose-sym)
open import Hopf.PolynomialDetector using (odd-square-zero)
open import Hopf.SquareStability using (sqClass)
open import Hopf.LoopingAction using (tag; tag-cast)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.CriticalSuspensionAction using (square; suspend)
open import Hopf.CriticalSuspensionUnstable using (sigma-square-all; suspend-killed)
import Hopf.CriticalEvaluationCore as Core
import Hopf.SuspendedDetectorPolynomial as Polynomial

private
  d = doubleℕ
  module Gap = Polynomial.FromRow even-row

  dadd : ∀ a b → d a + d b ≡ d (a + b)
  dadd zero b = refl
  dadd (suc a) b = cong (2 +_) (dadd a b)

  positive-double : ∀ a → 0 < a → 0 < d a
  positive-double a positive = subst (0 <_) (sym (double-as-sum a))
    (≤-trans positive ≤SumLeft)

  half< : ∀ k → pow2 k < pow2 (suc k)
  half< k = ≤-+-≤ (pow2-positive k) ≤-refl

opaque
  dyadic-true : ∀ a k → pow2 k ≤ a → choose₂ a (pow2 k) ≡ true
    → square (pow2 (suc k)) (tag (d a) (Core.yPow a))
      ≡ tag (d (a + pow2 k)) (Core.yPow (a + pow2 k))
  dyadic-true a k le bit = cong (λ r → square r (tag (d a) (Core.yPow a)))
      (sym (double-as-sum (pow2 k)))
    ∙ sym (tag-cast (dadd a (pow2 k)) (sqClass (d a) (d (pow2 k)) (Core.yPow a)))
    ∙ cong (tag (d (a + pow2 k))) (even-row a (pow2 k) le (dadd a (pow2 k))
      ∙ cong (λ b → if b then Core.yPow (a + pow2 k) else zeroH (d (a + pow2 k))) bit)

opaque
  dyadic-false : ∀ a k → pow2 k ≤ a → choose₂ a (pow2 k) ≡ false
    → sqClass (d a) (pow2 (suc k)) (Core.yPow a) ≡ zeroH (d a + pow2 (suc k))
  dyadic-false a k le bit = subst IsZero (sym graded) refl
    where
    IsZero : Hopf.LoopingAction.Gr Core.P → Type
    IsZero (n , x) = x ≡ zeroH n
    graded : square (pow2 (suc k)) (tag (d a) (Core.yPow a))
      ≡ tag (d (a + pow2 k)) (zeroH (d (a + pow2 k)))
    graded = cong (λ r → square r (tag (d a) (Core.yPow a))) (sym (double-as-sum (pow2 k)))
      ∙ sym (tag-cast (dadd a (pow2 k)) (sqClass (d a) (d (pow2 k)) (Core.yPow a)))
      ∙ cong (tag (d (a + pow2 k))) (even-row a (pow2 k) le (dadd a (pow2 k))
        ∙ cong (λ b → if b then Core.yPow (a + pow2 k) else zeroH (d (a + pow2 k))) bit)

-- h = 2^(k+1), b = h/2. Only the exponents 3b,4b,5b,6b
-- occur in the critical coefficient calculation.
module At (k t : ℕ) where
  b = pow2 k
  h = pow2 (suc k)
  h₂ = pow2 (suc (suc k))
  e₃ = h + b
  e₄ = h₂
  e₅ = h₂ + b
  e₆ = h₂ + h
  m₃ = t + d e₃
  m₄ = t + d e₄
  m₅ = t + d e₅
  m₆ = t + d e₆
  X = Core.SuspP t

  x₃ : Core.H m₃ X
  x₃ = Core.σ t (d e₃) (Core.yPow e₃)
  x₄ : Core.H m₄ X
  x₄ = Core.σ t (d e₄) (Core.yPow e₄)
  x₅ : Core.H m₅ X
  x₅ = Core.σ t (d e₅) (Core.yPow e₅)
  x₆ : Core.H m₆ X
  x₆ = Core.σ t (d e₆) (Core.yPow e₆)

  private
    pos₃ : 0 < d e₃
    pos₃ = positive-double e₃ (≤-trans (pow2-positive k) ≤SumRight)
    pos₄ : 0 < d e₄
    pos₄ = positive-double e₄ (pow2-positive (suc (suc k)))
    pos₅ : 0 < d e₅
    pos₅ = positive-double e₅ (≤-trans (pow2-positive k) ≤SumRight)

    e₃+b : e₃ + b ≡ e₄
    e₃+b = sym (+-assoc h b b)
    e₃+h : e₃ + h ≡ e₅
    e₃+h = sym (+-assoc h b h) ∙ cong (h +_) (+-comm b h) ∙ +-assoc h h b
    e₅+b : e₅ + b ≡ e₆
    e₅+b = sym (+-assoc h₂ b b)

    choose₃h : choose₂ e₃ h ≡ true
    choose₃h = choose-sym h b ∙ detector-critical k

    choose₅b : choose₂ e₅ b ≡ true
    choose₅b = cong (λ n → choose₂ n b) (+-comm h₂ b)
      ∙ power-low-columns b (suc (suc k)) b (<-trans (half< k) (half< (suc k)))
      ∙ choose-diagonal b

  opaque
    hop₃₄ : square h (tag m₃ x₃) ≡ tag m₄ x₄
    hop₃₄ = sigma-square-all t (d e₃) h pos₃ (Core.yPow e₃)
      ∙ cong (suspend t) (dyadic-true e₃ k ≤SumRight (detector-critical k)
        ∙ cong (λ n → tag (d n) (Core.yPow n)) e₃+b)

  opaque
    hop₃₅ : square h₂ (tag m₃ x₃) ≡ tag m₅ x₅
    hop₃₅ = sigma-square-all t (d e₃) h₂ pos₃ (Core.yPow e₃)
      ∙ cong (suspend t) (dyadic-true e₃ (suc k) ≤SumLeft choose₃h
        ∙ cong (λ n → tag (d n) (Core.yPow n)) e₃+h)

  opaque
    hop₅₆ : square h (tag m₅ x₅) ≡ tag m₆ x₆
    hop₅₆ = sigma-square-all t (d e₅) h pos₅ (Core.yPow e₅)
      ∙ cong (suspend t) (dyadic-true e₅ k ≤SumRight choose₅b
        ∙ cong (λ n → tag (d n) (Core.yPow n)) e₅+b)

  opaque
    small₃ : ∀ l → l ≤ k → sqClass m₃ (pow2 l) x₃ ≡ zeroH (m₃ + pow2 l)
    small₃ l le = suspend-killed t (d e₃) (pow2 l) pos₃ (Core.yPow e₃)
      (Gap.small-at (suc k) zero-<suc l (≤<-trans (pow2-mono le) (half< k)))

  opaque
    small₄ : ∀ l → l ≤ suc (suc k) → sqClass m₄ (pow2 l) x₄ ≡ zeroH (m₄ + pow2 l)
    small₄ l le = suspend-killed t (d e₄) (pow2 l) pos₄ (Core.yPow e₄)
      (Gap.primary (suc (suc k)) l le)

  private
    base-small₅ : ∀ l → l ≤ k → sqClass (d e₅) (pow2 l) (Core.yPow e₅) ≡ zeroH (d e₅ + pow2 l)
    base-small₅ zero le = odd-square-zero e₅ 0
    base-small₅ (suc i) le = dyadic-false e₅ i
      (≤-trans (<-weaken below) ≤SumRight)
      (cong (λ n → choose₂ n (pow2 i)) (+-comm h₂ b)
        ∙ power-low-columns b (suc (suc k)) (pow2 i)
          (<-trans below (<-trans (half< k) (half< (suc k))))
        ∙ power-interior k (pow2 i) (pow2-positive i) below)
      where
      below : pow2 i < b
      below = <≤-trans (half< i) (pow2-mono le)

  opaque
    small₅ : ∀ l → l ≤ k → sqClass m₅ (pow2 l) x₅ ≡ zeroH (m₅ + pow2 l)
    small₅ l le = suspend-killed t (d e₅) (pow2 l) pos₅ (Core.yPow e₅) (base-small₅ l le)
