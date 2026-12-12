{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalPartialDecoder where

-- The actual local decoder in the native integral-product degree,
-- with its pointwise EM presentation proved as a whole pointed map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω≃∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionLocalLoopCoordinates as Coordinates
import Hopf.StableRecognitionBorelLoopFlatten as Flatten
import Hopf.StableRecognitionBorelEMPartialLoopCoordinates as Partial
import Hopf.StableRecognitionSectionLoopEvaluation as Evaluate

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C
    module S = Coordinates.Sections B
    module E (d : ℕ) = Evaluate.At B (λ b → EM∙ (C b) d)

  decode : (k m : ℕ)
    → (Ω^ k) (L.Cochains (suc (suc (Height.height k m)))) ≃∙ L.Cochains (suc (suc m))
  decode zero m = idEquiv _ , refl
  decode (suc k) m = compEquiv∙ (Ω≃∙ (decode k (suc m))) (L.step (suc (suc m)))

  original-path : (k m : ℕ)
    → PathP (λ i → (Ω^ k) (L.Cochains (Flatten.height-two k m i)) ≃∙ L.Cochains (suc (suc m)))
        (L.coordinates∙ k (suc (suc m))) (decode k m)
  original-path zero m = refl
  original-path (suc k) m i = compEquiv∙ (Ω≃∙ (original-path k (suc m) i))
    (L.step (suc (suc m)))

  pointwise : (k m : ℕ)
    → ≃∙map (decode k m)
      ≡ S.map (λ b → ≃∙map (Partial.At.decode (C b) k m))
        ∘∙ ≃∙map (Layers.section-loops k B (λ b → EM∙ (C b) (suc (suc (Height.height k m)))))
  pointwise k m = transport (λ i → ≃∙map (original-path k m i)
      ≡ S.map (λ b → ≃∙map (Partial.At.original-path (C b) k m i))
        ∘∙ ≃∙map (Layers.section-loops k B (λ b → EM∙ (C b) (Flatten.height-two k m i))))
    (Coordinates.At.coordinates B C k (suc (suc m)))

  value : (k m : ℕ) (p : typ ((Ω^ k) (L.Cochains (suc (suc (Height.height k m)))))) (b : B)
    → fst (fst (decode k m)) p b
      ≡ fst (fst (Partial.At.decode (C b) k m))
          (fst (Cubical.Homotopy.Loopspace.Ω^→ k
            (E.evaluate (suc (suc (Height.height k m))) 0 b)) p)
  value k m p b = cong (λ f → fst f p b) (pointwise k m)
    ∙ cong (fst (fst (Partial.At.decode (C b) k m)))
        (E.value (suc (suc (Height.height k m))) k b p)
