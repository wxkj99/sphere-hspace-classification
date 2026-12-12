{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseNormalization where

-- The ACTUAL layer raise is the ordinary EM loop-encoding map in the
-- fixed normalized coordinates.  The next layer coordinate is moved
-- along the displayed finite height path, with its coefficient law.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.Base using (π; πHom; GrIso-πΩ-π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionWhiteheadNormalization as Normalize
import Hopf.StableRecognitionWhiteheadRaiseLayers as Raise
import Hopf.StableRecognitionWhiteheadRaiseCoefficients as Coefficients
import Hopf.StableRecognitionEMLoopCoefficient as Decoder
import Hopf.StableRecognitionEMLoopNormalization as Standard
import Hopf.StableRecognitionBorelEMLoopStep as Single
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Field
import Hopf.StableRecognitionPiLoopNaturality as PiNatural
import Hopf.StableRecognitionLoopReassociationNormalization as Reassociate
import Hopf.StableRecognitionEMMapFaithfulness as Faithful

module At (A : Type) (n q : ℕ) where
  private
    module C = Coefficients.At A n q
    module R = Raise.At A C.M C.a
    module S = Normalize.MappingLayer A n q
    module T = Normalize.MappingLayer A (suc n) q
    coefficient = Cohomology.coHomGr q ℤ/2 A
    module Exponent = Two.At ℤ/2 Field.field-double
    two = Exponent.cohomology-double A q
    module SourceNative = Standard.At coefficient two n
    module LoopStep = Single.At coefficient two (suc n)

  target-coordinate : fiber∙ R.target ≃∙ EM∙ coefficient (suc C.h)
  target-coordinate = subst
    (λ d → (Layers.At.Layer (Mapping.Mapping A d) (suc C.a)
      , Layers.At.layer-point (Mapping.Mapping A d) (suc C.a))
        ≃∙ EM∙ coefficient (suc C.h)) C.degree T.layer-to-EM

  private
    target-path : PathP
      (λ i → (Layers.At.Layer (Mapping.Mapping A (C.degree i)) (suc C.a)
        , Layers.At.layer-point (Mapping.Mapping A (C.degree i)) (suc C.a))
        ≃∙ EM∙ coefficient (suc C.h))
      T.layer-to-EM target-coordinate
    target-path = subst-filler
      (λ d → (Layers.At.Layer (Mapping.Mapping A d) (suc C.a)
        , Layers.At.layer-point (Mapping.Mapping A d) (suc C.a))
          ≃∙ EM∙ coefficient (suc C.h)) C.degree T.layer-to-EM

  target-normalization : (x : π (suc C.h) (fiber∙ R.target))
    → Iso.fun (fst (Decoder.native coefficient C.h))
        (fst (πHom C.h (≃∙map target-coordinate)) x)
      ≡ Iso.inv (fst C.target-coefficient) x
  target-normalization = transport
    (λ i → (x : π (suc C.h)
      (Layers.At.Layer (Mapping.Mapping A (C.degree i)) (suc C.a)
        , Layers.At.layer-point (Mapping.Mapping A (C.degree i)) (suc C.a)))
      → Iso.fun (fst (Decoder.native coefficient C.h))
          (fst (πHom C.h (≃∙map (target-path i))) x)
        ≡ Iso.inv (fst (C.target-path i)) x)
    (Standard.Mapping.standard-normalization A (suc n) q)

  left-map : fiber∙ R.source →∙ EM∙ coefficient C.h
  left-map = (≃∙map (Sections.em-step coefficient C.h) ∘∙ Ω→ (≃∙map target-coordinate))
    ∘∙ ≃∙map R.layer-raise

  private
    canonical = fst (fst (Normalize.canonical coefficient n))
    layer-action = fst (πHom (suc n) (≃∙map R.layer-raise))
    loop-action = fst (πHom (suc n) (Ω→ (≃∙map target-coordinate)))
    step-action = fst (πHom (suc n) (≃∙map (Sections.em-step coefficient C.h)))

    normalized-value : (x : π (suc (suc n)) (fiber∙ R.source))
      → canonical (fst (πHom (suc n) left-map) x)
        ≡ Iso.inv (fst C.source-coefficient) x
    normalized-value x = cong canonical
        (Normalize.π-compose (suc n)
            (≃∙map (Sections.em-step coefficient C.h) ∘∙ Ω→ (≃∙map target-coordinate))
            (≃∙map R.layer-raise) x
          ∙ Normalize.π-compose (suc n) (≃∙map (Sections.em-step coefficient C.h))
            (Ω→ (≃∙map target-coordinate)) (layer-action x))
      ∙ SourceNative.sphere-to-loop (step-action (loop-action (layer-action x)))
      ∙ LoopStep.formula (loop-action (layer-action x))
      ∙ cong (Iso.fun (fst (Decoder.native coefficient C.h)))
          (PiNatural.one (suc n) (≃∙map target-coordinate) (layer-action x))
      ∙ target-normalization
          (Iso.fun (fst (GrIso-πΩ-π {A = fiber∙ R.target} (suc n))) (layer-action x))
      ∙ cong (Iso.inv (fst C.target-coefficient))
          (sym (R.value (suc n) x
            ∙ Reassociate.group-coordinate (suc n) (fiber∙ R.target) (layer-action x)))
      ∙ C.inverse-square x

    normalized-π : (x : π (suc (suc n)) (fiber∙ R.source))
      → fst (πHom (suc n) left-map) x
        ≡ fst (πHom (suc n) (≃∙map S.layer-to-EM)) x
    normalized-π x = isoFunInjective (equivToIso (fst (Normalize.canonical coefficient n))) _ _
      (normalized-value x ∙ sym (S.coefficient-normalization x))

  normalized-raise : left-map ≡ ≃∙map S.layer-to-EM
  normalized-raise = →∙Homogeneous≡ (isHomogeneousEM C.h)
    (funExt λ x → cong (fst left-map) (sym (retEq (fst S.layer-to-EM) x))
      ∙ cong (λ h → fst h (fst (fst S.layer-to-EM) x)) on-EM
      ∙ cong (fst (≃∙map S.layer-to-EM)) (retEq (fst S.layer-to-EM) x))
    where
    inverse-source = ≃∙map (invEquiv∙ S.layer-to-EM)

    on-EM : left-map ∘∙ inverse-source ≡ ≃∙map S.layer-to-EM ∘∙ inverse-source
    on-EM = Faithful.At.faithful coefficient coefficient n
      (left-map ∘∙ inverse-source) (≃∙map S.layer-to-EM ∘∙ inverse-source)
      (λ x → Normalize.π-compose (suc n) left-map inverse-source x
        ∙ normalized-π (fst (πHom (suc n) inverse-source) x)
        ∙ sym (Normalize.π-compose (suc n) (≃∙map S.layer-to-EM) inverse-source x))
