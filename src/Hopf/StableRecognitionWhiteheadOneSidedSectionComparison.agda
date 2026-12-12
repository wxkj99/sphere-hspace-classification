{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneSidedSectionComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionWhiteheadLongRelativePairing as PointwiseOriginal
import Hopf.StableRecognitionWhiteheadOneSidedRelative as PointwiseCanonical
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadOneSidedSectionRestriction as Canonical

module At (B : Type) (F : B → Type) (M N w v s : ℕ)
  (comparison : (z : B)
    → PointwiseOriginal.At.relative-pairing (F z) M N (suc w) (suc v) (suc s)
      ≡ PointwiseCanonical.First.pairing (F z) M N (suc w) v s) where
  module C = Canonical.At B F M N w v s
  module S = Sections.At B F M N (suc w) (suc v) (suc s)

  section-comparison : S.pairing ≡ C.long-pairing
  section-comparison = cong
    (Dependent.Pairing.pairing B C.XL.upper C.XL.lower-stage
      C.YL.upper C.YL.lower-stage C.ZL.upper C.ZL.lower-stage
      C.XL.transition C.YL.transition C.ZL.transition)
    (funExt comparison)
