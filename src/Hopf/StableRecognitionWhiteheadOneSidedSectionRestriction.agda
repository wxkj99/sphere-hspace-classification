{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneSidedSectionRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionWhiteheadCanonicalRestriction as Restriction
import Hopf.StableRecognitionWhiteheadOneSidedRestriction as Pointwise
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural

module At (B : Type) (F : B → Type) (M N w v u : ℕ) where
  a b : ℕ
  a = suc w
  b = suc v

  module XL = Sections.Layer B F M a (suc u)
  module YL = Sections.Layer B F N b (suc u)
  module ZL = Sections.Layer B F (M + N) (a + b) (suc u)
  module XS = Sections.Layer B F M a 1
  module YS = Sections.Layer B F N b 1
  module ZS = Sections.Layer B F (M + N) (a + b) 1

  private
    module L (z : B) = Restriction.At (Mapping.Mapping (F z) M) a u
    module R (z : B) = Restriction.At (Mapping.Mapping (F z) N) b u
    module T (z : B) = Restriction.At (Mapping.Mapping (F z) (M + N)) (a + b) u
    module PL (z : B) = Relative.First (F z) M N a v u
    module PS (z : B) = Relative.First (F z) M N a v 0
    module P (z : B) = Pointwise.At (F z) M N w v u

  module S = Natural.Pairing B
    XL.upper XL.lower-stage YL.upper YL.lower-stage ZL.upper ZL.lower-stage
    XS.upper XS.lower-stage YS.upper YS.lower-stage ZS.upper ZS.lower-stage
    XL.transition YL.transition ZL.transition XS.transition YS.transition ZS.transition
    L.map R.map T.map PL.pairing PS.pairing P.compatibility

  left-restrict : XL.layer →∙ XS.layer
  left-restrict = S.L.section-map

  right-restrict : YL.layer →∙ YS.layer
  right-restrict = S.R.section-map

  target-restrict : ZL.layer →∙ ZS.layer
  target-restrict = S.T.section-map

  long-pairing : XL.layer ⋀∙ YL.layer →∙ Ω ZL.layer
  long-pairing = S.P.pairing

  short-pairing : XS.layer ⋀∙ YS.layer →∙ Ω ZS.layer
  short-pairing = S.Q.pairing

  compatibility : Ω→ target-restrict ∘∙ long-pairing
    ≡ short-pairing ∘∙ (left-restrict ⋀→∙ right-restrict)
  compatibility = S.compatibility
