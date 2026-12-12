{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialLinearExt where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Bool using (Bool; false; _⊕_; isSetBool)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.MilnorPolynomialLinear as Polynomial

module At (N : ℕ) where
  open Polynomial.At N

  opaque
    on-span : (f g : P → Bool) → f z ≡ g z
      → (∀ p q → f (p ⊞ q) ≡ f p ⊕ f q)
      → (∀ p q → g (p ⊞ q) ≡ g p ⊕ g q)
      → (∀ rs → f (monomial rs) ≡ g (monomial rs)) → ∀ p → f p ≡ g p
    on-span f g nil f+ g+ mono p = PT.rec (isSetBool (f p) (g p)) finish (span p)
      where
      on-list : ∀ xs → f (sumPoly xs) ≡ g (sumPoly xs)
      on-list [] = nil
      on-list (rs ∷ xs) = f+ (monomial rs) (sumPoly xs)
        ∙ cong₂ _⊕_ (mono rs) (on-list xs) ∙ sym (g+ (monomial rs) (sumPoly xs))
      finish : (Σ[ xs ∈ List Mon ] (sumPoly xs ≡ p)) → f p ≡ g p
      finish (xs , same) = cong f (sym same) ∙ on-list xs ∙ cong g same
