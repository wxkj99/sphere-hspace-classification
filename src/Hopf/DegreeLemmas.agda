{-# OPTIONS --safe #-}
module Hopf.DegreeLemmas where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2; pow2-positive)

-- Desuspending the positive l-th factor costs exactly one degree,
-- even at the lower boundary q = a (where the coefficient has degree 0).
loop-factor-degree : ∀ m a q → 1 ≤ a → a ≤ q
  → predℕ (m + a) + (q ∸ a) ≡ m + predℕ q
loop-factor-degree m zero q pos aq = Empty.rec (¬-<-zero pos)
loop-factor-degree m (suc a) q pos aq =
  cong (_+ b) (cong predℕ (+-suc m a)) ∙ sym (+-assoc m a b)
    ∙ cong (m +_) (cong predℕ (+-comm (suc a) b ∙ ≤-∸-+-cancel aq))
  where b = q ∸ suc a

double-as-sum : ∀ n → doubleℕ n ≡ n + n
double-as-sum zero = refl
double-as-sum (suc n) = cong suc (cong suc (double-as-sum n) ∙ sym (+-suc n n))

private
  double-add : ∀ a b → doubleℕ (a + b) ≡ doubleℕ a + doubleℕ b
  double-add zero b = refl
  double-add (suc a) b = cong (λ x → suc (suc x)) (double-add a b)

  double-half : ∀ j → 1 ≤ j → doubleℕ (pow2 (predℕ j)) ≡ pow2 j
  double-half zero pos = Empty.rec (¬-<-zero pos)
  double-half (suc j) _ = double-as-sum (pow2 j)

critical-degree : ∀ j s → 1 ≤ j
  → s + doubleℕ (pow2 j + pow2 (predℕ j)) ≡ (s + doubleℕ (pow2 j)) + pow2 j
critical-degree j s pos = cong (s +_) (double-add h (pow2 (predℕ j))
  ∙ cong (doubleℕ h +_) (double-half j pos)) ∙ +-assoc s (doubleℕ h) h
  where h = pow2 j
