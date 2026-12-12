{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLocalSectionRaise where

-- A specified pointwise EM normalization descends through the actual
-- section-loop coordinate.  The geometric caller supplies the proved
-- whole layer/section square, not merely pointwise pi equalities.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLoopCoordinates as SectionMaps

module At (B : Type) (C : B → AbGroup ℓ-zero) (q : ℕ)
  (X Y : B → Pointed₀) (u : (b : B) → X b →∙ Ω (Y b))
  (old : (b : B) → X b →∙ EM∙ (C b) q)
  (next : (b : B) → Y b →∙ EM∙ (C b) (suc q))
  (normalized : (b : B)
    → (≃∙map (Layers.em-step (C b) q) ∘∙ Ω→ (next b)) ∘∙ u b ≡ old b) where
  private
    module H = Local.At B C
    module S = SectionMaps.Sections B
    target-family : B → Pointed₀
    target-family b = EM∙ (C b) (suc q)
    step-map : Πᵘ∙ B (λ b → Ω (target-family b)) →∙ H.Cochains q
    step-map = S.map (λ b → ≃∙map (Layers.em-step (C b) q))
    next-map : Πᵘ∙ B Y →∙ H.Cochains (suc q)
    next-map = S.map next
    next-loop-map : Πᵘ∙ B (λ b → Ω (Y b)) →∙ Πᵘ∙ B (λ b → Ω (target-family b))
    next-loop-map = S.map (λ b → Ω→ (next b))
    transpose-target : Ω (H.Cochains (suc q)) →∙ Πᵘ∙ B (λ b → Ω (target-family b))
    transpose-target = ≃∙map (Layers.section-loop B target-family)
    transpose-Y : Ω (Πᵘ∙ B Y) →∙ Πᵘ∙ B (λ b → Ω (Y b))
    transpose-Y = ≃∙map (Layers.section-loop B Y)
    combined : Πᵘ∙ B (λ b → Ω (Y b)) →∙ H.Cochains q
    combined = S.map (λ b → ≃∙map (Layers.em-step (C b) q) ∘∙ Ω→ (next b))

    step-square : ≃∙map (H.step q) ≡ step-map ∘∙ transpose-target
    step-square = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousEM {G = C b} q)) refl

    cochain-square : ≃∙map (H.step q) ∘∙ Ω→ next-map ≡ combined ∘∙ transpose-Y
    cochain-square = cong (_∘∙ Ω→ next-map) step-square
      ∙ ∘∙-assoc step-map transpose-target (Ω→ next-map)
      ∙ cong (step-map ∘∙_) (S.loop next)
      ∙ sym (∘∙-assoc step-map next-loop-map transpose-Y)

  module WithSections (Source Target : Pointed₀)
    (old-components : Source →∙ Πᵘ∙ B X)
    (next-components : Target →∙ Πᵘ∙ B Y)
    (raise : Source →∙ Ω Target)
    (square : (transpose-Y ∘∙ Ω→ next-components) ∘∙ raise
      ≡ S.map u ∘∙ old-components) where

    old-coordinate : Source →∙ H.Cochains q
    old-coordinate = S.map old ∘∙ old-components

    next-coordinate : Target →∙ H.Cochains (suc q)
    next-coordinate = next-map ∘∙ next-components

    normalization : (≃∙map (H.step q) ∘∙ Ω→ next-coordinate) ∘∙ raise
      ≡ old-coordinate
    normalization =
      cong (λ h → (≃∙map (H.step q) ∘∙ h) ∘∙ raise)
        (Ω→∘∙ next-map next-components)
      ∙ cong (_∘∙ raise)
          (sym (∘∙-assoc (≃∙map (H.step q)) (Ω→ next-map) (Ω→ next-components)))
      ∙ cong (λ h → (h ∘∙ Ω→ next-components) ∘∙ raise) cochain-square
      ∙ cong (_∘∙ raise) (∘∙-assoc combined transpose-Y (Ω→ next-components))
      ∙ ∘∙-assoc combined (transpose-Y ∘∙ Ω→ next-components) raise
      ∙ cong (combined ∘∙_) square
      ∙ sym (∘∙-assoc combined (S.map u) old-components)
      ∙ cong (λ h → S.map h ∘∙ old-components) (funExt normalized)
