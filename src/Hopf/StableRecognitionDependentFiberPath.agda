{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural
import Hopf.StableRecognitionSmashNullSquareSplit as Path

-- The exact inverse path-induced fiber coordinate commutes with
-- assembling a family.  The induction retains all point paths,
-- including the inverse equivalence's JRefl normalization.
module At (B : Type) (X₁ X₀ : B → Pointed₀) where
  Arrows : Type
  Arrows = (b : B) → X₁ b →∙ X₀ b

  sections : Arrows → Πᵘ∙ B X₁ →∙ Πᵘ∙ B X₀
  sections = Dependent.Map.sections B X₁ X₀

  pointwise-inverse : (f g : Arrows) → f ≡ g
    → (b : B) → fiber∙ (g b) →∙ fiber∙ (f b)
  pointwise-inverse f g p b = Path.inverse-map (cong fiber∙ (λ i → p i b))

  assembled-inverse : (f g : Arrows) → f ≡ g
    → fiber∙ (sections g) →∙ fiber∙ (sections f)
  assembled-inverse f g p = Natural.FiberMap.section-map B X₁ X₀ X₁ X₀ g f
    (pointwise-inverse f g p)

  inverse : (f g : Arrows) (p : f ≡ g)
    → assembled-inverse f g p ≡ Path.inverse-map (cong fiber∙ (cong sections p))
  inverse f g p = J
    (λ g p → assembled-inverse f g p ≡ Path.inverse-map (cong fiber∙ (cong sections p)))
    (cong (Natural.FiberMap.section-map B X₁ X₀ X₁ X₀ f f)
        (funExt λ b → Path.inverse-refl (fiber∙ (f b)))
     ∙ sym (Path.inverse-refl (fiber∙ (sections f)))) p
