{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionPairingLoop where

-- Combine the genuine fiber-of-sections product square with its actual
-- last EM step BEFORE specializing the fiber spaces to Whitehead covers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelSectionPairingCoordinates as Coordinates
import Hopf.StableRecognitionBorelSectionLoopCoordinates as Loops

module At (B : Type)
  (X₁ X₀ Y₁ Y₀ Z₁ Z₀ : B → Pointed₀)
  (i : (b : B) → X₁ b →∙ X₀ b)
  (j : (b : B) → Y₁ b →∙ Y₀ b)
  (s : (b : B) → Z₁ b →∙ Z₀ b)
  (C D E : B → AbGroup ℓ-zero) (k l h : ℕ)
  (left : (b : B) → fiber∙ (i b) ≃∙ EM∙ (C b) k)
  (right : (b : B) → fiber∙ (j b) ≃∙ EM∙ (D b) l)
  (target : (b : B) → fiber∙ (s b) ≃∙ EM∙ (E b) (suc h))
  (μ : (b : B) → fiber∙ (i b) ⋀∙ fiber∙ (j b) →∙ Ω (fiber∙ (s b)))
  (ν : (b : B) → EM∙ (C b) k ⋀∙ EM∙ (D b) l →∙ EM∙ (E b) h)
  (square : (b : B)
    → ≃∙map (compEquiv∙ (Ω≃∙ (target b)) (Sections.em-step (E b) h)) ∘∙ μ b
      ≡ ν b ∘∙ (≃∙map (left b) ⋀→∙ ≃∙map (right b))) where
  private
    module X = Dependent.Map B X₁ X₀ i
    module Y = Dependent.Map B Y₁ Y₀ j
    module Z = Dependent.Map B Z₁ Z₀ s
    module P = Dependent.Pairing B X₁ X₀ Y₁ Y₀ Z₁ Z₀ i j s μ
    module LE = Local.At B E
    module S = Coordinates.At B X₁ X₀ Y₁ Y₀ Z₁ Z₀ i j s
      (λ b → EM∙ (C b) k) (λ b → EM∙ (D b) l) (λ b → EM∙ (E b) h)
      left right (λ b → compEquiv∙ (Ω≃∙ (target b)) (Sections.em-step (E b) h))
      μ ν square (λ b → isHomogeneousEM {G = E b} h)
    module L = Loops.At B (λ b → fiber∙ (s b)) E h target
      (fiber∙ Z.sections) Z.pointwise

  open S public using (left-coordinate; right-coordinate; standard)

  original = P.pairing

  target-layer-coordinate : fiber∙ Z.sections ≃∙ LE.Cochains (suc h)
  target-layer-coordinate = L.coordinate

  opaque
    coordinates :
      (≃∙map (LE.step h) ∘∙ Ω→ (≃∙map target-layer-coordinate)) ∘∙ original
      ≡ standard ∘∙ (≃∙map left-coordinate ⋀→∙ ≃∙map right-coordinate)
    coordinates = cong (_∘∙ original) (sym L.selected) ∙ S.coordinates
