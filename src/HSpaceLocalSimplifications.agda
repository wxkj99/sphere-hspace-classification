{-# OPTIONS --cubical --safe #-}

module HSpaceLocalSimplifications where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; injSuc)
open import Cubical.Data.Int using (ℤ; pos; negsuc; abs; isEven)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Hopf.Conclusion using (Odd)
open import Hopf.Dimensions using (Allowed)
open import HSpaceMereClassification public using (AllowedDimension)

-- The absolute value equation fixes the integer to either +1 or -1;
-- both representatives are odd.
abs-one-is-odd : ∀ {z : ℤ} → abs z ≡ 1 → Odd z
abs-one-is-odd {pos n} p = subst (λ m → isEven (pos m) ≡ false) (sym p) refl
abs-one-is-odd {negsuc n} p =
  subst (λ m → isEven (negsuc m) ≡ false) (sym (injSuc p)) refl

-- Reindexing d = 2 + n as D = suc n.
allowed-to-dimension : ∀ {n : ℕ} → Allowed (2 + n) → AllowedDimension (suc n)
allowed-to-dimension {n} (inl p) = inr (inl (cong suc (injSuc (injSuc p))))
allowed-to-dimension {n} (inr (inl p)) = inr (inr (inl (cong suc (injSuc (injSuc p)))))
allowed-to-dimension {n} (inr (inr p)) = inr (inr (inr (cong suc (injSuc (injSuc p)))))
