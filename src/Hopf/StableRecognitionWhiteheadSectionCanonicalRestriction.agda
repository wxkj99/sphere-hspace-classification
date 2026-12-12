{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSectionCanonicalRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLongRestriction as Original
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadCanonicalRestriction as Pointwise
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural
import Hopf.StableRecognitionDependentFiberPath as FamilyPath
import Hopf.StableRecognitionSmashNullSquareSplit as Path

-- This identifies the assembled restriction with the ORIGINAL section
-- LES map, retaining both the composite-arrow coordinate and the
-- length-one-to-adjacent coordinate.  No connectivity of sections is
-- inferred from the connectivity of their fibers.
module At (B : Type) (F : B → Type) (M a s n : ℕ) where
  module R = Original.Sections B F M a s n
  module L = Sections.Layer B F M a (suc s)
  module S = Sections.Layer B F M a 1
  module P (b : B) = Pointwise.At (Mapping.Mapping (F b) M) a s

  actual-long : (b : B) → L.upper b →∙ L.lower-stage b
  actual-long b = P.Actual.F.source b

  adjacent : (b : B) → S.upper b →∙ S.lower-stage b
  adjacent b = P.R.W.transition∙ b a

  module LongPath = FamilyPath.At B L.upper L.lower-stage
  module ShortPath = FamilyPath.At B S.upper S.lower-stage

  long-family-path : actual-long ≡ L.transition
  long-family-path i b = P.long-path b i

  short-family-path : S.transition ≡ adjacent
  short-family-path i b = P.short-path b i

  long-path : R.Actual.F.source ≡ L.section-transition
  long-path = R.composite-normalization

  short-path : S.section-transition ≡ R.Actual.F.target
  short-path = cong ShortPath.sections short-family-path

  inverse-long : L.layer →∙ R.Actual.F.source-fiber
  inverse-long = Path.inverse-map (cong fiber∙ long-path)

  inverse-short : R.Actual.F.target-fiber →∙ S.layer
  inverse-short = Path.inverse-map (cong fiber∙ short-path)

  original-map : L.layer →∙ S.layer
  original-map = inverse-short ∘∙ (R.Actual.F.pointed-map ∘∙ inverse-long)

  module Assembled = Natural.FiberMap B L.upper L.lower-stage
    S.upper S.lower-stage L.transition S.transition P.map

  map : L.layer →∙ S.layer
  map = Assembled.section-map

  private
    module IL = Natural.FiberMap B L.upper L.lower-stage L.upper L.lower-stage
      L.transition actual-long P.inverse-long
    module IS = Natural.FiberMap B S.upper S.lower-stage S.upper S.lower-stage
      adjacent S.transition P.inverse-short
    module Middle = Natural.FiberMap B L.upper L.lower-stage S.upper S.lower-stage
      actual-long adjacent P.Actual.F.pointed-map

    long-coordinate : IL.section-map ≡ inverse-long
    long-coordinate = LongPath.inverse actual-long L.transition long-family-path

    short-coordinate : IS.section-map ≡ inverse-short
    short-coordinate = ShortPath.inverse S.transition adjacent short-family-path

    middle-coordinate : Middle.section-map ≡ R.Actual.F.pointed-map
    middle-coordinate = refl

    homogeneous : isHomogeneous S.layer
    homogeneous = subst isHomogeneous
      (sym (ua∙ (fst S.pointwise) (snd S.pointwise)))
      (isHomogeneousPi (λ b → P.S.homogeneous b))

  coordinate-value : (x : typ L.layer) → fst map x ≡ fst original-map x
  coordinate-value x =
    cong (λ h → fst IS.section-map (fst Middle.section-map (fst h x))) long-coordinate
    ∙ cong (λ h → fst IS.section-map (fst h (fst inverse-long x))) middle-coordinate
    ∙ cong (λ h → fst h (fst R.Actual.F.pointed-map (fst inverse-long x))) short-coordinate

  coordinate : map ≡ original-map
  coordinate = →∙Homogeneous≡ homogeneous (funExt coordinate-value)
