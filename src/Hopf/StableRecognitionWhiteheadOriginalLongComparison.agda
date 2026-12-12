{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOriginalLongComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionWhiteheadLongRelativePairing as PointwiseOriginal
import Hopf.StableRecognitionWhiteheadOneSidedRelative as PointwiseCanonical
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Original
import Hopf.StableRecognitionWhiteheadOneSidedSectionRestriction as Canonical
import Hopf.StableRecognitionWhiteheadOneSidedSectionComparison as SectionComparison

module At (B : Type) (F : B → Type) (M N w v s n m : ℕ)
  (comparison : (z : B)
    → PointwiseOriginal.At.relative-pairing (F z) M N (suc w) (suc v) (suc s)
      ≡ PointwiseCanonical.First.pairing (F z) M N (suc w) v s) where
  module O = Original.Actual B F M N (suc w) (suc v) s n m
  module S = Sections.At B F M N (suc w) (suc v) (suc s)
  module C = Canonical.At B F M N w v s

  coordinates : (S.left-layer ⋀∙ S.right-layer →∙ Ω S.target-layer)
    → O.left-space ⋀∙ O.right-space →∙ Ω O.target-space
  coordinates μ = Ω→ (≃∙map (invEquiv∙ O.target-coordinate)) ∘∙
    (μ ∘∙ (≃∙map O.left-coordinate ⋀→∙ ≃∙map O.right-coordinate))

  canonical : O.left-space ⋀∙ O.right-space →∙ Ω O.target-space
  canonical = coordinates C.long-pairing

  long-comparison : O.pairing ≡ canonical
  long-comparison = cong coordinates
    (SectionComparison.At.section-comparison B F M N w v s comparison)
