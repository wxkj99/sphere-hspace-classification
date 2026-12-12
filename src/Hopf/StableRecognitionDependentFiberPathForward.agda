{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberPathForward where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry

-- The specified forward path-induced fibre map commutes with the
-- actual assembly of sections, including the complete basepoint path.
module At (B : Type) (X₁ X₀ : B → Pointed₀) where
  Arrows : Type
  Arrows = (b : B) → X₁ b →∙ X₀ b

  sections : Arrows → Πᵘ∙ B X₁ →∙ Πᵘ∙ B X₀
  sections = Dependent.Map.sections B X₁ X₀

  pointwise : (f g : Arrows) → f ≡ g
    → (b : B) → fiber∙ (f b) →∙ fiber∙ (g b)
  pointwise f g p b = Carry.carry (cong fiber∙ (λ i → p i b))

  assembled : (f g : Arrows) → f ≡ g
    → fiber∙ (sections f) →∙ fiber∙ (sections g)
  assembled f g p = Natural.FiberMap.section-map B X₁ X₀ X₁ X₀ f g (pointwise f g p)

  forward : (f g : Arrows) (p : f ≡ g)
    → assembled f g p ≡ Carry.carry (cong fiber∙ (cong sections p))
  forward f g p = J
    (λ g p → assembled f g p ≡ Carry.carry (cong fiber∙ (cong sections p)))
    (cong (Natural.FiberMap.section-map B X₁ X₀ X₁ X₀ f f)
        (funExt λ b → Carry.carry-refl (fiber∙ (f b)))
      ∙ sym (Carry.carry-refl (fiber∙ (sections f)))) p
