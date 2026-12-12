{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialCompose where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Vec.Base using (Vec; map)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialSubstitution as Evaluation
import Hopf.MilnorPolynomialGenerators as Generators

private
  variable ℓ : Level
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

opaque
  change-constants : (R : CommRing ℓ) (f g : CommRingHom ℤ/2CommRing R)
    → (∀ a → fst f a ≡ fst g a) → ∀ N (images : Vec (fst R) N) p
    → Evaluation.Evaluate.evaluate R f N images p ≡ Evaluation.Evaluate.evaluate R g N images p
  change-constants R f g same N images = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
    (λ p → Evaluation.Evaluate.evaluate R f N images p ≡ Evaluation.Evaluate.evaluate R g N images p)
    (λ _ → CommRingStr.is-set (snd R) _ _) refl
    (λ rs a → cong (λ c → CommRingStr._·_ (snd R) c (Evaluation.Product.value R images rs)) (same a))
    (λ p q → cong₂ (CommRingStr._+_ (snd R)) p q)

module At (N : ℕ) where
  open Generators.At N

  opaque
    composition : ∀ xs ys p → substitute xs (substitute ys p) ≡ substitute (map (substitute xs) ys) p
    composition xs ys p = Evaluation.Natural.evaluation constants (substitution xs) N ys p
      ∙ change-constants ring (Evaluation.Natural.composite constants (substitution xs)) constants
        (substitute-constant xs) N (map (substitute xs) ys) p

    on-variables : ∀ xs → map (substitute xs) variables ≡ xs
    on-variables xs = Generators.Images.on-variables ring constants N xs
