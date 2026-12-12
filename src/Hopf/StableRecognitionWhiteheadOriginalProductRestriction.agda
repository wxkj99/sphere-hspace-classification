{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOriginalProductRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionWhiteheadLongRelativePairing as PointwiseOriginal
import Hopf.StableRecognitionWhiteheadOneSidedRelative as PointwiseCanonical
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Original
import Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing as Canonical
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Integral
import Hopf.StableRecognitionWhiteheadOriginalLongComparison as LongComparison

-- This explicit consumer does not prove the outstanding original-source
-- comparison.  It records precisely that remaining input and then
-- supplies the ORIGINAL product's actual LES restriction equation.
module At (B : Type) (F : B → Type) (M N w v s n m : ℕ)
  (comparison : (z : B)
    → PointwiseOriginal.At.relative-pairing (F z) M N (suc w) (suc v) (suc s)
      ≡ PointwiseCanonical.First.pairing (F z) M N (suc w) v s) where

  module C = Canonical.At B F M N w v s n m
  module O = Original.Actual B F M N (suc w) (suc v) s n m
  module S = Sections.At B F M N (suc w) (suc v) (suc s)

  module L = LongComparison.At B F M N w v s n m comparison

  long-comparison : O.pairing ≡ C.long-pairing
  long-comparison = L.long-comparison

  restriction : Ω→ C.Z.R.R.Actual.F.pointed-map ∘∙ O.pairing
    ≡ C.short-pairing ∘∙ (C.X.R.R.Actual.F.pointed-map ⋀→∙ C.Y.R.R.Actual.F.pointed-map)
  restriction = cong (Ω→ C.Z.R.R.Actual.F.pointed-map ∘∙_) long-comparison
    ∙ C.restriction

  on-original-product : (x : fst (LongDiagram.L C.X.R.R.diagram))
    (y : fst (LongDiagram.L C.Y.R.R.diagram))
    → fst (LongDiagram.restrict C.Z.R.R.diagram) (Bilinear.value O.bilinear x y)
      ≡ Bilinear.value C.short-bilinear (fst (LongDiagram.restrict C.X.R.R.diagram) x)
        (fst (LongDiagram.restrict C.Y.R.R.diagram) y)
  on-original-product x y =
    cong (λ μ → fst (LongDiagram.restrict C.Z.R.R.diagram)
      (Integral.At.product O.left-space O.right-space O.target-space μ n m x y)) long-comparison
    ∙ C.on-product x y
