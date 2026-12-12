{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelEMPartialLoopCoordinates where

-- The genuine partial EM decoder agrees with the original integral
-- product's loop-coordinate on lowest coefficients.  The recursion
-- retains the original pi/loop reindexing at every step; no orientation
-- convention or higher cohomology generation assumption is inserted.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω≃∙; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionWhiteheadNormalization as Composition
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionEMLoopCoefficient as Coefficient
import Hopf.StableRecognitionBorelEMLoopStep as Step
import Hopf.StableRecognitionBorelLoopFlatten as Flatten
import Hopf.StableRecognitionPiLoopNaturality as Natural
import Hopf.StableRecognitionSmashIntegralPairing as Integral

module At (C : AbGroup ℓ-zero) where
  decode : (k m : ℕ)
    → (Ω^ k) (EM∙ C (suc (suc (Height.height k m)))) ≃∙ EM∙ C (suc (suc m))
  decode zero m = idEquiv _ , refl
  decode (suc k) m = compEquiv∙ (Ω≃∙ (decode k (suc m))) (Layers.em-step C (suc (suc m)))

  original-path : (k m : ℕ)
    → PathP (λ i → (Ω^ k) (EM∙ C (Flatten.height-two k m i)) ≃∙ EM∙ C (suc (suc m)))
        (Layers.em-loops C k (suc (suc m))) (decode k m)
  original-path zero m = refl
  original-path (suc k) m i = compEquiv∙ (Ω≃∙ (original-path k (suc m) i))
    (Layers.em-step C (suc (suc m)))

  module ExponentTwo (two : Two.ExponentTwo C) where
    coefficient : (k m : ℕ)
      (x : fst (πGr (suc m) ((Ω^ k) (EM∙ C (suc (suc (Height.height k m)))))))
      → Iso.fun (fst (Coefficient.native C (suc m)))
          (fst (πHom (suc m) (≃∙map (decode k m))) x)
        ≡ Iso.fun (fst (Coefficient.native C (suc (Height.height k m))))
          (Iso.fun (fst (Integral.loop-coordinate
            (EM∙ C (suc (suc (Height.height k m)))) k m)) x)
    coefficient zero m x = cong (Iso.fun (fst (Coefficient.native C (suc m))))
      (Identity.π-identity (suc m) (EM∙ C (suc (suc m))) x)
    coefficient (suc k) m x =
      cong (Iso.fun (fst (Coefficient.native C (suc m))))
        (Composition.π-compose (suc m) (≃∙map (Layers.em-step C (suc (suc m))))
          (Ω→ (≃∙map (decode k (suc m)))) x)
      ∙ Step.At.formula C two (suc m)
          (fst (πHom (suc m) (Ω→ (≃∙map (decode k (suc m))))) x)
      ∙ cong (Iso.fun (fst (Coefficient.native C (suc (suc m)))))
          (Natural.one (suc m) (≃∙map (decode k (suc m))) x)
      ∙ coefficient k (suc m)
          (Iso.fun (fst (GrIso-πΩ-π
            {A = (Ω^ k) (EM∙ C (suc (suc (Height.height k (suc m)))))} (suc m))) x)
