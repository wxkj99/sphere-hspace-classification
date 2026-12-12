{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualSectionCup where

-- Instantiate section-coordinate naturality on the ORIGINAL mapping
-- layers.  The target coordinate is identified with the actual Local
-- EM step after Omega of the original layer-to-sections equivalence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelLayerPairingDegrees as Degrees
import Hopf.StableRecognitionBorelLayerCup as Candidate
import Hopf.StableRecognitionBorelLayerCupCoordinateSquare as Pointwise
import Hopf.StableRecognitionBorelSectionPairingLoop as Coordinates

module At (B : Type) (F : B → Type) (n j q r : ℕ) where
  private
    d = Mapping.height (suc (suc n)) j
    target-height = suc (suc d)
    module L (b : B) = Layers.At (F b) n j q r
    module D (b : B) = Degrees.At (F b) n j q r
    module U (b : B) = Candidate.At (F b) n j q r
    module C (b : B) = Coefficients.Coefficients (F b) q r
    module NX (b : B) = Normalization.MappingLayer (F b) n q
    module NY (b : B) = Normalization.MappingLayer (F b) j r
    module NZ (b : B) = Normalization.MappingLayer (F b) (suc d) (q +' r)
    module X = Sections.Family B F n q
    module Y = Sections.Family B F j r
    module Z = Sections.Family B F (suc d) (q +' r)
    module E = Local.At B C.E
    module Family = Layers.Family B F n j q r

    c-family d-family e-family : B → Pointed₀
    c-family b = EM∙ (C.C b) (suc (suc n))
    d-family b = EM∙ (C.D b) (suc (suc j))
    e-family b = EM∙ (C.E b) target-height

    local-square : (b : B) → ≃∙map (L.target-coordinate b) ∘∙ D.original b
      ≡ U.standard b ∘∙ (≃∙map (NX.layer-to-EM b) ⋀→∙ ≃∙map (NY.layer-to-EM b))
    local-square b = Pointwise.At.original-square (F b) n j q r

    module S = Coordinates.At B L.left-upper L.left-lower L.right-upper L.right-lower
      L.target-upper L.target-lower L.left-arrow L.right-arrow L.target-arrow
      C.C C.D C.E (suc (suc n)) (suc (suc j)) target-height
      NX.layer-to-EM NY.layer-to-EM NZ.layer-to-EM
      D.original U.standard local-square

  original = Family.section-pairing D.original
  standard = S.standard

  left-selected : ≃∙map S.left-coordinate ≡ ≃∙map X.layer-to-sections
  left-selected = →∙Homogeneous≡
    (isHomogeneousPi (λ b → isHomogeneousEM {G = C.C b} (suc (suc n)))) refl

  right-selected : ≃∙map S.right-coordinate ≡ ≃∙map Y.layer-to-sections
  right-selected = →∙Homogeneous≡
    (isHomogeneousPi (λ b → isHomogeneousEM {G = C.D b} (suc (suc j)))) refl

  opaque
    target-layer-selected : ≃∙map S.target-layer-coordinate ≡ ≃∙map Z.layer-to-sections
    target-layer-selected = →∙Homogeneous≡
      (isHomogeneousPi (λ b → isHomogeneousEM {G = C.E b} (suc target-height))) refl

    coordinates :
      (≃∙map (E.step target-height) ∘∙ Ω→ (≃∙map Z.layer-to-sections)) ∘∙ original
      ≡ standard ∘∙ (≃∙map X.layer-to-sections ⋀→∙ ≃∙map Y.layer-to-sections)
    coordinates = cong
      (λ e → (≃∙map (E.step target-height) ∘∙ Ω→ e) ∘∙ original)
      (sym target-layer-selected)
      ∙ S.coordinates
      ∙ cong (standard ∘∙_) (cong₂ _⋀→∙_ left-selected right-selected)
