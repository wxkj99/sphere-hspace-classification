{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerCupCoordinateSquare where

-- Freeze the actual pointwise layer-coordinate square before section
-- assembly.  Double inversion is proved for an arbitrary equivalence,
-- so elaboration need not expand the actual EM recognition equivalences.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelLayerPairingDegrees as Degrees
import Hopf.StableRecognitionBorelLayerCup as Candidate
import Hopf.StableRecognitionBorelLayerActualCup as Actual

opaque
  inverse-double : {X Y : Type} (e : X ≃ Y) (x : X)
    → invEq (invEquiv e) x ≡ fst e x
  inverse-double e x = sym (secEq e (invEq (invEquiv e) x))
    ∙ cong (fst e) (secEq (invEquiv e) x)

module At (A : Type) (n j q r : ℕ) where
  private
    module L = Layers.At A n j q r
    module D = Degrees.At A n j q r
    module U = Candidate.At A n j q r
    module C = Coefficients.Coefficients A q r
    module NX = Normalization.MappingLayer A n q
    module NY = Normalization.MappingLayer A j r
    target-height = suc (suc (Mapping.height (suc (suc n)) j))

  opaque
    candidate-square : ≃∙map L.target-coordinate ∘∙ U.candidate
      ≡ U.standard ∘∙ (≃∙map NX.layer-to-EM ⋀→∙ ≃∙map NY.layer-to-EM)
    candidate-square = ⋀→∙Homogeneous≡ (isHomogeneousEM {G = C.E} target-height)
      (λ x y → secEq (fst L.target-coordinate)
          (fst U.standard (inr (invEq (fst L.left-coordinate) x , invEq (fst L.right-coordinate) y)))
        ∙ cong (λ z → fst U.standard (inr z))
            (λ i → inverse-double (fst NX.layer-to-EM) x i , inverse-double (fst NY.layer-to-EM) y i))

    original-square : ≃∙map L.target-coordinate ∘∙ D.original
      ≡ U.standard ∘∙ (≃∙map NX.layer-to-EM ⋀→∙ ≃∙map NY.layer-to-EM)
    original-square = cong (≃∙map L.target-coordinate ∘∙_) (Actual.At.equality A n j q r)
      ∙ candidate-square
