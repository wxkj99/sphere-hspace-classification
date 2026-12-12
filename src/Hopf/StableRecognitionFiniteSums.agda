{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteSums where

open import Cubical.Foundations.Prelude
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_)
open import Hopf.MilnorForwardCoefficients using (Advance; doneA; keepA; riseA; sumAdvance)
import Hopf.StableRecognitionCohomologyTotal as Total

module Sum (X : Type) where
  open Total.On X
  sum : (cs : List ℕ) → (Advance cs → Total) → Total
  sum [] f = f doneA
  sum (c ∷ cs) f = sum cs (λ s → f (keepA c s)) ⊞ sum cs (λ s → f (riseA c s))

  congruent : ∀ cs (f g : Advance cs → Total) → (∀ s → f s ≡ g s) → sum cs f ≡ sum cs g
  congruent [] f g equal = equal doneA
  congruent (c ∷ cs) f g equal = cong₂ _⊞_
    (congruent cs _ _ (λ s → equal (keepA c s))) (congruent cs _ _ (λ s → equal (riseA c s)))

  zero : ∀ cs → sum cs (λ _ → z) ≡ z
  zero [] = refl
  zero (c ∷ cs) = cong₂ _⊞_ (zero cs) (zero cs) ∙ add-unit z

  left-product : ∀ x cs f → x ⊗ sum cs f ≡ sum cs (λ s → x ⊗ f s)
  left-product x [] f = refl
  left-product x (c ∷ cs) f = mul-add x _ _
    ∙ cong₂ _⊞_ (left-product x cs _) (left-product x cs _)

  select : Bool → Total → Total
  select false x = z
  select true x = x
  select-zero : ∀ b → select b z ≡ z
  select-zero false = refl
  select-zero true = refl
  select-add : ∀ b c x → select (b ⊕ c) x ≡ select b x ⊞ select c x
  select-add false false x = sym (add-unit z)
  select-add false true x = sym (unit-add x)
  select-add true false x = sym (add-unit x)
  select-add true true x = sym (double x)
  select-and : ∀ b c x → select b (select c x) ≡ select (b and c) x
  select-and false c x = refl
  select-and true c x = refl

  scalar-sum : ∀ cs (f : Advance cs → Bool) x
    → sum cs (λ s → select (f s) x) ≡ select (sumAdvance cs f) x
  scalar-sum [] f x = refl
  scalar-sum (c ∷ cs) f x = cong₂ _⊞_ (scalar-sum cs _ x) (scalar-sum cs _ x)
    ∙ sym (select-add _ _ x)

module Map (X Y : Type) (f : Total.On.Total X → Total.On.Total Y)
  (linear : ∀ x y → f (Total.On._⊞_ X x y) ≡ Total.On._⊞_ Y (f x) (f y)) where
  module A = Sum X
  module B = Sum Y
  through : ∀ cs g → f (A.sum cs g) ≡ B.sum cs (λ s → f (g s))
  through [] g = refl
  through (c ∷ cs) g = linear _ _ ∙ cong₂ (Total.On._⊞_ Y)
    (through cs _) (through cs _)
