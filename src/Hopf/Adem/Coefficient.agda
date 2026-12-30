{-# OPTIONS --safe #-}
module Hopf.Adem.Coefficient where

open import Basics
open import Hopf.Adem.Parity using (above-row)
open import Hopf.Dimensions using (double-as-sum)
open import Hopf.Adem.Binary

opaque
  support : ∀ a b i → norm a b i ≡ true → i + i ≤ a
  support a b zero _ = zero-≤
  support 0 b (suc i) p = Empty.rec (false≢true p)
  support 1 b (suc i) p = Empty.rec (false≢true p)
  support (suc (suc a)) 0 (suc i) p = Empty.rec (false≢true p)
  support (suc (suc a)) (suc b) (suc i) p =
    suc-≤-suc (subst (_≤ suc a) (sym (+-suc i i)) (suc-≤-suc (support a b i p)))

  hit : ∀ a b → doubleℕ b ≤ a → norm a b b ≡ true
  hit a zero p = refl
  hit zero (suc b) p = Empty.rec (¬-<-zero p)
  hit 1 (suc b) p = Empty.rec (¬-<-zero (pred-≤-pred p))
  hit (suc (suc a)) (suc b) p = hit a b (pred-≤-pred (pred-≤-pred p))

  miss : ∀ a b t → doubleℕ b ≤ a → ¬ (b ≡ t) → norm a b t ≡ false
  miss a zero zero p neq = Empty.rec (neq refl)
  miss zero zero (suc t) p neq = refl
  miss 1 zero (suc t) p neq = refl
  miss (suc (suc a)) zero (suc t) p neq = refl
  miss a (suc b) zero p neq = above-row b a (≤-trans (suc-≤-suc (≤-suc bound)) p)
    where bound : b ≤ doubleℕ b
          bound = subst (b ≤_) (sym (double-as-sum b)) ≤SumLeft
  miss zero (suc b) (suc t) p neq = Empty.rec (¬-<-zero p)
  miss 1 (suc b) (suc t) p neq = Empty.rec (¬-<-zero (pred-≤-pred p))
  miss (suc (suc a)) (suc b) (suc t) p neq =
    miss a b t (pred-≤-pred (pred-≤-pred p)) (λ q → neq (cong suc q))
