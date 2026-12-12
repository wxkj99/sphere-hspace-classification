{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionPairingCoordinates where

-- Naturality of the ORIGINAL dependent-fiber section pairing under
-- specified pointwise coordinates.  The target is a loop of the actual
-- section fiber; its Omega(pointwise) correction is calculated, not
-- assumed strict.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using
  (_⋀∙_; _⋀→∙_; _⋀∙→refl_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω≃∙)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections

module At (B : Type)
  (X₁ X₀ Y₁ Y₀ Z₁ Z₀ : B → Pointed₀)
  (i : (b : B) → X₁ b →∙ X₀ b)
  (j : (b : B) → Y₁ b →∙ Y₀ b)
  (s : (b : B) → Z₁ b →∙ Z₀ b)
  (C D E : B → Pointed₀)
  (left : (b : B) → fiber∙ (i b) ≃∙ C b)
  (right : (b : B) → fiber∙ (j b) ≃∙ D b)
  (target : (b : B) → Ω (fiber∙ (s b)) ≃∙ E b)
  (μ : (b : B) → fiber∙ (i b) ⋀∙ fiber∙ (j b) →∙ Ω (fiber∙ (s b)))
  (ν : (b : B) → C b ⋀∙ D b →∙ E b)
  (square : (b : B) → ≃∙map (target b) ∘∙ μ b
    ≡ ν b ∘∙ (≃∙map (left b) ⋀→∙ ≃∙map (right b)))
  (homogeneous : (b : B) → isHomogeneous (E b)) where
  private
    module X = Dependent.Map B X₁ X₀ i
    module Y = Dependent.Map B Y₁ Y₀ j
    module Z = Dependent.Map B Z₁ Z₀ s
    module P = Dependent.Pairing B X₁ X₀ Y₁ Y₀ Z₁ Z₀ i j s μ

  left-coordinate : fiber∙ X.sections ≃∙ Πᵘ∙ B C
  left-coordinate = compEquiv∙ X.pointwise
    (Sections.sections-equivalence B (λ b → fiber∙ (i b)) C left)

  right-coordinate : fiber∙ Y.sections ≃∙ Πᵘ∙ B D
  right-coordinate = compEquiv∙ Y.pointwise
    (Sections.sections-equivalence B (λ b → fiber∙ (j b)) D right)

  target-coordinate : Ω (fiber∙ Z.sections) ≃∙ Πᵘ∙ B E
  target-coordinate = compEquiv∙ (Ω≃∙ Z.pointwise)
    (compEquiv∙ (Sections.section-loop B (λ b → fiber∙ (s b)))
      (Sections.sections-equivalence B (λ b → Ω (fiber∙ (s b))) E target))

  private
    evaluate-smash : (b : B) → Πᵘ∙ B C ⋀∙ Πᵘ∙ B D →∙ C b ⋀∙ D b
    evaluate-smash b = (λ f → f b) ⋀∙→refl (λ g → g b)

  standard : Πᵘ∙ B C ⋀∙ Πᵘ∙ B D →∙ Πᵘ∙ B E
  fst standard z b = fst (ν b) (fst (evaluate-smash b) z)
  snd standard h b = snd (ν b) h

  target-value : (p : typ (Ω (fiber∙ Z.sections))) (b : B)
    → fst (≃∙map target-coordinate) p b
      ≡ fst (≃∙map (target b)) (λ h → fst (Z.evaluate b) (p h))
  target-value p b = cong
    (λ loop → fst (≃∙map (target b)) (λ h → loop h b))
    (sym (rUnit (cong (Iso.fun Z.pointwiseIso) p)))

  opaque
    coordinates : ≃∙map target-coordinate ∘∙ P.pairing
      ≡ standard ∘∙ (≃∙map left-coordinate ⋀→∙ ≃∙map right-coordinate)
    coordinates = ⋀→∙Homogeneous≡ (isHomogeneousPi homogeneous)
      (λ x y → funExt λ b → target-value (fst P.pairing (inr (x , y))) b
        ∙ cong (λ f → fst f (inr (fst (X.evaluate b) x , fst (Y.evaluate b) y))) (square b))
