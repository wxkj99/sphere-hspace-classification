module Hopf.PolynomialDetector where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Data.Nat
open PlusBis using (_+'_; +'≡+; +'-assoc; +'-comm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; SqH; SqH-top; cupH)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.SquareStability using (sqClass)
open import Hopf.DegreeLemmas using (double-as-sum)
import Bott.Coh.K2 as K2
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
private
  odd-zero = K2.K2-odd ℤ/2CommRing
open import Hopf.CriticalEvaluationCore using (P; y; yPow)
private
  z : ∀ {X : Type} n → H n X
  z n = E.0ₕ n {G = ℤ/2}
  d = doubleℕ
  double-add : ∀ t k → d (t + k) ≡ d t + d k
  double-add zero k = refl
  double-add (suc t) k = cong (2 +_) (double-add t k)
  twice : ∀ k → d k ≡ 2 · k
  twice k = double-as-sum k ∙ cong (k +_) (sym (+-zero k))
  odd : ∀ t k → d t + suc (d k) ≡ suc (2 · (t + k))
  odd t k = +-suc (d t) (d k) ∙ cong suc (sym (double-add t k) ∙ twice (t + k))

odd-square-zero : ∀ t k → sqClass (d t) (suc (d k)) (yPow t) ≡ z (d t + suc (d k))
odd-square-zero t k = subst (λ n → (x : H n P) → x ≡ z n) (sym (odd t k)) (odd-zero (t + k)) _

-- The endpoints of the Cartan row need no coefficientwise convolution.
zeroth-square : ∀ t → subst (λ n → H n P) (+-zero (d t)) (sqClass (d t) 0 (yPow t)) ≡ yPow t
zeroth-square t = sq-unit (d t) (yPow t)

top-square-native : ∀ t → SqH (d t) (d t) ≤-refl (yPow t) ≡ cupH (d t) (d t) (yPow t) (yPow t)
top-square-native t = SqH-top (d t) (yPow t)
