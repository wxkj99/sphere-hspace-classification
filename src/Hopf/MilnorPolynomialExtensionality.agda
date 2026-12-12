{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialExtensionality where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialSeparation as Separation
import Hopf.MilnorPolynomialProfiles as Profiles

private
  xor-self : ∀ b → b ⊕ b ≡ false
  xor-self false = refl
  xor-self true = refl

module At (N : ℕ) where
  open Polynomial.At N

  opaque
    double : ∀ p → p ⊞ p ≡ z
    double p = Separation.At.zero-kernel N (p ⊞ p) λ n a → xor-self (evaluate n p a)

    equal : ∀ p q → (∀ n a → evaluate n p a ≡ evaluate n q a) → p ≡ q
    equal p q same = sym (add-unit p)
      ∙ cong (p ⊞_) (sym (double q)) ∙ add-assoc p q q
      ∙ cong (_⊞ q) (Separation.At.zero-kernel N (p ⊞ q) λ n a →
          cong (_⊕ evaluate n q a) (same n a) ∙ xor-self (evaluate n q a))
      ∙ unit-add q

    canonical : ∀ rs → Profiles.At.encoded N (profile rs) ≡ monomial rs
    canonical rs = equal (Profiles.At.encoded N (profile rs)) (monomial rs)
      λ n a → Profiles.At.represents N n (profile rs) (Profiles.profile-bounded rs) a
