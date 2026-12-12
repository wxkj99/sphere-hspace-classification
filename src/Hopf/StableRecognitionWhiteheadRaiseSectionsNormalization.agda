{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseSectionsNormalization where

-- The original whole section-layer raise in its specified normalized
-- EM-section coordinates.  The target coordinate carries the actual
-- finite height path from the next original Family, including q = 0.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism using (isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionWhiteheadNormalization as Normalize
import Hopf.StableRecognitionWhiteheadRaiseNormalization as Pointwise
import Hopf.StableRecognitionWhiteheadRaiseLayers as PointwiseRaise
import Hopf.StableRecognitionWhiteheadRaiseSectionLayers as Raise
import Hopf.StableRecognitionWhiteheadLooping as Looping
import Hopf.StableRecognitionSectionFiberLoops as Components
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLoopCoordinates as SectionMaps
import Hopf.StableRecognitionLocalSectionRaise as General
import Hopf.StableRecognitionFiniteDecoderStep as Height

module At (B : Type) (F : B → Type) (n q : ℕ) where
  a h M : ℕ
  a = suc (suc (suc n))
  h = suc (suc n)
  M = Mapping.height a q

  Coefficient : B → AbGroup ℓ-zero
  Coefficient b = Cohomology.coHomGr q ℤ/2 (F b)

  private
    module H = Local.At B Coefficient
    module S = Sections.Family B F n q
    module T = Sections.Family B F (suc n) q
    module R = Raise.At B F M a
    module P (b : B) = Looping.MappingTower (F b) M
    module N (b : B) = Pointwise.At (F b) n q
    module C = Components.At B
      (λ b → P.T.space∙ b (suc (suc a))) (λ b → P.T.space∙ b (suc a))
      (λ b → P.T.transition∙ b (suc a))
    module G = General.At B Coefficient h
      (λ b → fiber∙ (P.S.transition∙ b a)) (λ b → fiber∙ (P.T.transition∙ b (suc a)))
      (λ b → ≃∙map (PointwiseRaise.At.layer-raise (F b) M a))
      (λ b → ≃∙map (Normalize.MappingLayer.layer-to-EM (F b) n q))
      (λ b → ≃∙map (N.target-coordinate b))
      (λ b → N.normalized-raise b)
    NextFamily : B → Pointed₀
    NextFamily b = fiber∙ (P.T.transition∙ b (suc a))

    section-square : Path (fiber∙ R.source →∙ Πᵘ∙ B (λ b → Ω (NextFamily b)))
      ((≃∙map (Sections.section-loop B NextFamily) ∘∙ Ω→ C.pointwise) ∘∙ ≃∙map R.layer-raise)
      (SectionMaps.Sections.map B
        (λ b → ≃∙map (PointwiseRaise.At.layer-raise (F b) M a)) ∘∙ R.source-components)
    section-square = (λ i → C.square i ∘∙ ≃∙map R.layer-raise) ∙ R.pointwise

    module W = G.WithSections (fiber∙ R.source) (fiber∙ R.target)
      R.source-components C.pointwise (≃∙map R.layer-raise) section-square

  target-coordinate : fiber∙ R.target ≃∙ H.Cochains (suc h)
  target-coordinate = compEquiv∙
    (isoToEquiv (Layers.Sections.pointwiseIso B F (suc M) (suc a)) , refl)
    (Sections.sections-equivalence B _ _ (λ b → N.target-coordinate b))

  degree : Mapping.height (suc a) q ≡ suc M
  degree = Height.height-suc a q

  private
    pointwise-path : (b : B) → PathP
      (λ i → (Layers.At.Layer (Mapping.Mapping (F b) (degree i)) (suc a)
        , Layers.At.layer-point (Mapping.Mapping (F b) (degree i)) (suc a))
          ≃∙ EM∙ (Coefficient b) (suc h))
      (Normalize.MappingLayer.layer-to-EM (F b) (suc n) q) (N.target-coordinate b)
    pointwise-path b = subst-filler
      (λ d → (Layers.At.Layer (Mapping.Mapping (F b) d) (suc a)
        , Layers.At.layer-point (Mapping.Mapping (F b) d) (suc a))
          ≃∙ EM∙ (Coefficient b) (suc h)) degree
      (Normalize.MappingLayer.layer-to-EM (F b) (suc n) q)

  target-path : PathP
    (λ i → (Layers.Sections.Layer B F (degree i) (suc a)
      , Layers.Sections.layer-point B F (degree i) (suc a))
        ≃∙ H.Cochains (suc h))
    T.layer-to-sections target-coordinate
  target-path i = compEquiv∙
    (isoToEquiv (Layers.Sections.pointwiseIso B F (degree i) (suc a)) , refl)
    (Sections.sections-equivalence B _ _ (λ b → pointwise-path b i))

  normalized-raise : (≃∙map (H.step h) ∘∙ Ω→ (≃∙map target-coordinate))
      ∘∙ ≃∙map R.layer-raise
    ≡ ≃∙map S.layer-to-sections
  normalized-raise = W.normalization
