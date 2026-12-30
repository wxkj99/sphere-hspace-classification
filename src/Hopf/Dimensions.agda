{-# OPTIONS --safe #-}
module Hopf.Dimensions where

open import Basics

pow2 : ℕ → ℕ
pow2 zero = 1
pow2 (suc e) = pow2 e + pow2 e

pow2-positive : ∀ e → 1 ≤ pow2 e
pow2-positive zero = ≤-refl
pow2-positive (suc e) = ≤-trans (pow2-positive e) ≤SumLeft

positive-pred : ∀ w → 1 ≤ w → suc (predℕ w) ≡ w
positive-pred zero impossible = Empty.rec (¬-<-zero impossible)
positive-pred (suc _) _ = refl

double-as-sum : ∀ n → doubleℕ n ≡ n + n
double-as-sum zero = refl
double-as-sum (suc n) = cong suc (cong suc (double-as-sum n) ∙ sym (+-suc n n))

bracket : (n : ℕ) → Σ[ a ∈ ℕ ] Σ[ r ∈ ℕ ] ((r < pow2 a) × (r + pow2 a ≡ suc n))
bracket zero = 0 , 0 , ≤-refl , refl
bracket (suc n) with bracket n
... | a , r , p , path with ≤-split p
... | inl smaller = a , suc r , smaller , cong suc path
... | inr carry = suc a , 0 , pow2-positive (suc a) , (cong (_+ pow2 a) (sym carry) ∙ cong suc path)
