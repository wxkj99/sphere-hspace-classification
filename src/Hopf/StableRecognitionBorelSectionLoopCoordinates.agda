{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionLoopCoordinates where

-- Freeze the section/Omega/EM-step diagram at arbitrary specified
-- coordinates, before inserting any concrete Whitehead layers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLoopCoordinates as LocalLoops

module At (B : Type) (X : B → Pointed₀) (C : B → AbGroup ℓ-zero) (n : ℕ)
  (e : (b : B) → X b ≃∙ EM∙ (C b) (suc n))
  (Source : Pointed₀) (pointwise : Source ≃∙ Πᵘ∙ B X) where
  private
    module L = Local.At B C
    module Map = LocalLoops.Sections B
    high : B → Pointed₀
    high b = EM∙ (C b) (suc n)
    low : B → Pointed₀
    low b = EM∙ (C b) n

  coordinate : Source ≃∙ L.Cochains (suc n)
  coordinate = compEquiv∙ pointwise (Sections.sections-equivalence B X high e)

  loop-coordinate : Ω Source ≃∙ L.Cochains n
  loop-coordinate = compEquiv∙ (Ω≃∙ pointwise)
    (compEquiv∙ (Sections.section-loop B X)
      (Sections.sections-equivalence B (λ b → Ω (X b)) low
        (λ b → compEquiv∙ (Ω≃∙ (e b)) (Sections.em-step (C b) n))))

  private
    em-map : (b : B) → X b →∙ high b
    em-map b = ≃∙map (e b)
    em-sections = Map.map em-map
    loop-em-sections = Map.map (λ b → Ω→ (em-map b))
    p = ≃∙map pointwise
    transpose = ≃∙map (Sections.section-loop B X)
    em-transpose = ≃∙map (Sections.section-loop B high)
    em-step = Map.map (λ b → ≃∙map (Sections.em-step (C b) n))

    step : ≃∙map (L.step n) ≡ em-step ∘∙ em-transpose
    step = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousEM {G = C b} n)) refl

  opaque
    selected : ≃∙map loop-coordinate ≡ ≃∙map (L.step n) ∘∙ Ω→ (≃∙map coordinate)
    selected = sym
      (cong (≃∙map (L.step n) ∘∙_) (Ω→∘∙ em-sections p)
       ∙ sym (∘∙-assoc (≃∙map (L.step n)) (Ω→ em-sections) (Ω→ p))
       ∙ cong (λ f → (f ∘∙ Ω→ em-sections) ∘∙ Ω→ p) step
       ∙ cong (_∘∙ Ω→ p) (∘∙-assoc em-step em-transpose (Ω→ em-sections))
       ∙ cong (λ f → (em-step ∘∙ f) ∘∙ Ω→ p) (Map.loop em-map)
       ∙ cong (_∘∙ Ω→ p) (sym (∘∙-assoc em-step loop-em-sections transpose)))
