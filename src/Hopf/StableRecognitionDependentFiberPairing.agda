{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
open import Cubical.Homotopy.Loopspace using (Ω)

module Map (B : Type) (X Y : B → Pointed₀) (f : (b : B) → X b →∙ Y b) where

  sections : Πᵘ∙ B X →∙ Πᵘ∙ B Y
  fst sections u b = fst (f b) (u b)
  snd sections i b = snd (f b) i

  -- This is function extensionality for the actual section fiber.  It
  -- requires no connectivity of the section type and no choice principle.
  pointwiseIso : Iso (typ (fiber∙ sections)) ((b : B) → typ (fiber∙ (f b)))
  Iso.fun pointwiseIso (u , p) b = u b , (λ i → p i b)
  Iso.inv pointwiseIso z = (λ b → fst (z b)) , (λ i b → snd (z b) i)
  Iso.sec pointwiseIso z = refl
  Iso.ret pointwiseIso z = refl

  pointwise : fiber∙ sections ≃∙ Πᵘ∙ B (λ b → fiber∙ (f b))
  pointwise = isoToEquiv pointwiseIso , refl

  assemble : Πᵘ∙ B (λ b → fiber∙ (f b)) →∙ fiber∙ sections
  assemble = Iso.inv pointwiseIso , refl

  evaluate : (b : B) → fiber∙ sections →∙ fiber∙ (f b)
  fst (evaluate b) z = Iso.fun pointwiseIso z b
  snd (evaluate b) = refl

module Pairing (B : Type)
  (X₁ X₀ Y₁ Y₀ Z₁ Z₀ : B → Pointed₀)
  (i : (b : B) → X₁ b →∙ X₀ b)
  (j : (b : B) → Y₁ b →∙ Y₀ b)
  (s : (b : B) → Z₁ b →∙ Z₀ b)
  (μ : (b : B) → fiber∙ (i b) ⋀∙ fiber∙ (j b) →∙ Ω (fiber∙ (s b))) where

  module X = Map B X₁ X₀ i
  module Y = Map B Y₁ Y₀ j
  module Z = Map B Z₁ Z₀ s

  evaluate-smash : (b : B)
    → fiber∙ X.sections ⋀∙ fiber∙ Y.sections
      →∙ fiber∙ (i b) ⋀∙ fiber∙ (j b)
  evaluate-smash b = fst (X.evaluate b) ⋀∙→refl fst (Y.evaluate b)

  -- The common base B is retained; this is a pointwise product of
  -- dependent sections, not a product over two independently chosen b's.
  pairing : fiber∙ X.sections ⋀∙ fiber∙ Y.sections →∙ Ω (fiber∙ Z.sections)
  fst pairing z r = fst Z.assemble (λ b → fst (μ b) (fst (evaluate-smash b) z) r)
  snd pairing q r = fst Z.assemble (λ b → snd (μ b) q r)

  product-value : (x : typ (fiber∙ X.sections)) (y : typ (fiber∙ Y.sections))
    → fst pairing (inr (x , y))
      ≡ (λ r → fst Z.assemble
        (λ b → fst (μ b) (inr (fst (X.evaluate b) x , fst (Y.evaluate b) y)) r))
  product-value x y = refl
