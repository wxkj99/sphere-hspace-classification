{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSectionFiberLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionLocalLoopCoordinates as Maps
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections

module At (B : Type) (A C : B → Pointed₀)
  (f : (b : B) → A b →∙ C b) where

  section-arrow : Πᵘ∙ B A →∙ Πᵘ∙ B C
  section-arrow = Maps.Sections.map B f

  pointwise : fiber∙ section-arrow →∙ Πᵘ∙ B (λ b → fiber∙ (f b))
  fst pointwise (x , p) b = x b , λ i → p i b
  snd pointwise = refl

  loop-components : Ω (fiber∙ section-arrow) →∙ Πᵘ∙ B (λ b → Ω (fiber∙ (f b)))
  fst loop-components p b i = fst (p i) b , λ j → snd (p i) j b
  snd loop-components = refl

  square : ≃∙map (Sections.section-loop B (λ b → fiber∙ (f b))) ∘∙ Ω→ pointwise
    ≡ loop-components
  square = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousPath _ _))
    (funExt λ p → funExt λ b → sym (rUnit (fst loop-components p b)))
