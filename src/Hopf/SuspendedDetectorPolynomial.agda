module Hopf.SuspendedDetectorPolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; true; false; if_then_else_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; predℕ)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.DetectorParity using (power-interior; detector-lower; detector-critical; detectorExponent)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.DetectorPowers using (powers-nonzero)
open import Hopf.PolynomialDetector using (odd-square-zero)
open import Hopf.SquareStability using (sqClass)
open import Hopf.LoopingAction using (Gr; tag; tag-cast)
open import Hopf.ActionLaws using (zeroH)
import Hopf.CriticalEvaluationCore as S
import Hopf.SuspendedDetectorLift as L
open import Cubical.Foundations.Pointed using (_→∙_)

private
  d = doubleℕ
  degree : ∀ t u → d t + d u ≡ d (t + u)
  degree zero u = refl
  degree (suc t) u = cong (2 +_) (degree t u)

-- This is the polynomial action alone, in its native polynomial degree.
-- No lifts, suspended evaluations, or secondary classes occur here.
EvenRow : Type
EvenRow = (t u : ℕ) → u ≤ t → (e : d t + d u ≡ d (t + u))
  → subst (λ n → S.H n S.P) e (sqClass (d t) (d u) (S.yPow t))
  ≡ (if choose₂ t u then S.yPow (t + u) else zeroH (d (t + u)))

module FromRow (row : EvenRow) where
  private
    isZero : Gr S.P → Type
    isZero (n , x) = x ≡ zeroH n
    Killed : ℕ → ℕ → Type
    Killed t r = sqClass (d t) r (S.yPow t) ≡ zeroH (d t + r)

    -- pow2 (suc i) is additively 2*pow2 i, not definitionally
    -- doubleℕ (pow2 i). Keep both this shift and the target-degree cast.
    at-dyadic : ∀ t i → pow2 i ≤ t →
      Killed t (pow2 (suc i)) ≡ ((if choose₂ t (pow2 i) then S.yPow (t + pow2 i) else zeroH {S.P} (d (t + pow2 i))) ≡ zeroH {S.P} (d (t + pow2 i)))
    at-dyadic t i le = cong (Killed t) (sym (double-as-sum u))
      ∙ cong isZero (sym (tag-cast (degree t u) (sqClass (d t) (d u) (S.yPow t)))
                   ∙ cong (tag (d (t + u))) (row t u le (degree t u)))
      where u = pow2 i

    false-entry : ∀ t i → pow2 i ≤ t → choose₂ t (pow2 i) ≡ false → Killed t (pow2 (suc i))
    false-entry t i le p = transport (sym (at-dyadic t i le))
      (cong (λ b → if b then S.yPow (t + pow2 i) else zeroH {S.P} (d (t + pow2 i))) p)

    true-entry : ∀ t i → pow2 i ≤ t → choose₂ t (pow2 i) ≡ true → ¬ Killed t (pow2 (suc i))
    true-entry t i le p q = powers-nonzero (t + pow2 i)
      (sym (cong (λ b → if b then S.yPow (t + pow2 i) else zeroH {S.P} (d (t + pow2 i))) p) ∙ transport (at-dyadic t i le) q)

    half< : ∀ i → pow2 i < pow2 (suc i)
    half< i = ≤-+-≤ (pow2-positive i) ≤-refl

    half-mono : ∀ a b → a + a < b + b → a < b
    half-mono a b p = <-·-cancelˡ {k = 1} (subst2 _<_ (cong (a +_) (sym (Cubical.Data.Nat.+-zero a)))
      (cong (b +_) (sym (Cubical.Data.Nat.+-zero b))) p)

  primary : ∀ k l → l ≤ k → Killed (pow2 k) (pow2 l)
  primary k zero _ = odd-square-zero (pow2 k) 0
  primary k (suc i) bound = false-entry (pow2 k) i (<-weaken below) (power-interior k (pow2 i) (pow2-positive i) below)
    where below = <≤-trans (half< i) (pow2-mono bound)

  private
    small′ : ∀ a l → pow2 l < pow2 (suc a) → Killed (detectorExponent a) (pow2 l)
    small′ a zero _ = odd-square-zero (detectorExponent a) 0
    small′ a (suc i) p = false-entry (detectorExponent a) i (≤-trans (<-weaken below) ≤SumRight)
      (detector-lower a (pow2 i) (pow2-positive i) below)
      where below = half-mono (pow2 i) (pow2 a) p

  small-at : ∀ k → 1 ≤ k → (l : ℕ) → pow2 l < pow2 k
    → Killed (pow2 k + pow2 (predℕ k)) (pow2 l)
  small-at zero b = Empty.rec (¬-<-zero b)
  small-at (suc a) _ = small′ a

  nonzero-at : ∀ k → 1 ≤ k → ¬ Killed (pow2 k + pow2 (predℕ k)) (pow2 k)
  nonzero-at zero b = Empty.rec (¬-<-zero b)
  nonzero-at (suc a) _ = true-entry (detectorExponent a) a ≤SumRight (detector-critical a)

  module Bottom (k : ℕ) where
    private
      h = pow2 k
      m = d h
      pos : 1 ≤ m
      pos = subst (1 ≤_) (sym (double-as-sum h)) (≤-trans (pow2-positive k) ≤SumLeft)
      module Base = L.At k m pos (S.P , S.baseP 0)

    pointed : PT.∥ Σ[ g ∈ ((S.P , S.baseP 0) →∙ (S.F k m , S.f₀ k m)) ]
      (S.pull m (fst g) (S.u k m) ≡ S.yPow h) ∥₁
    pointed = Base.pointed-lift (S.yPow h) (primary k)
