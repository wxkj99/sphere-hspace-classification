{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadCanonicalRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (≤SumRight; ≤-sucℕ)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionWhiteheadLongLayers as Layers
import Hopf.StableRecognitionWhiteheadCoverMaps as Covers
import Hopf.StableRecognitionLongRelativeLES as LES
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionFiberPathConnect as PathConnect
import Hopf.StableRecognitionSmashNullSquareSplit as Path

-- The restriction below is DEFINED through the specified original
-- composite-arrow fiber map.  Both long and length-one coordinates
-- remain visible; the adjacent arrow is not identified judgmentally
-- with strict-down at length one.
module At (Y : Pointed₀) (a s : ℕ) where
  module R = Restriction.Pointwise Y a s
  module L = Layers.At Y a (suc s)
  module S = Layers.At Y a 1
  module C = Covers.At Y
  module Actual = LES.Composite (typ (R.W.space∙ R.high))
    (typ (R.W.space∙ (suc a))) (typ (R.W.space∙ a)) (pt (R.W.space∙ R.high))
    (fst R.upper) (R.W.transition a) 0

  long-path : Actual.F.source ≡ L.long-map
  long-path = ΣPathP (funExt R.composite-value , refl)

  short-path : S.long-map ≡ R.W.transition∙ a
  short-path = C.bound-independent a (suc a) ≤SumRight ≤-sucℕ ∙ C.adjacent a

  inverse-long : L.Layer →∙ Actual.F.source-fiber
  inverse-long = Path.inverse-map (cong fiber∙ long-path)

  inverse-short : Actual.F.target-fiber →∙ S.Layer
  inverse-short = Path.inverse-map (cong fiber∙ short-path)

  map : L.Layer →∙ S.Layer
  map = inverse-short ∘∙ (Actual.F.pointed-map ∘∙ inverse-long)

  module LongConnect = Boundary.Strict (typ (R.W.space∙ R.high))
    (typ (R.W.space∙ a)) (pt (R.W.space∙ R.high)) (fst L.long-map)
  module ActualConnect = Boundary.Strict (typ (R.W.space∙ R.high))
    (typ (R.W.space∙ a)) (pt (R.W.space∙ R.high)) (fst Actual.F.source)
  module ShortConnect = Boundary.Strict (typ (R.W.space∙ (suc a)))
    (typ (R.W.space∙ a)) (pt (R.W.space∙ (suc a))) (fst S.long-map)

  private
    long-value : (p : typ (Ω (R.W.space∙ a)))
      → fst inverse-long (fst LongConnect.simple p) ≡ fst ActualConnect.simple p
    long-value p =
      cong (fst inverse-long) (sym (cong (λ h → fst h p) LongConnect.basic-normalization))
      ∙ cong (λ h → fst h p) (PathConnect.backward Actual.F.source L.long-map long-path)
      ∙ cong (λ h → fst h p) ActualConnect.basic-normalization

  connect-value : (p : typ (Ω (R.W.space∙ a)))
    → fst map (fst LongConnect.simple p) ≡ fst ShortConnect.simple p
  connect-value p = cong (λ x → fst inverse-short (fst Actual.F.pointed-map x)) (long-value p)
    ∙ cong (λ h → fst h p) (PathConnect.backward S.long-map (R.W.transition∙ a) short-path)
    ∙ cong (λ h → fst h p) ShortConnect.basic-normalization

  connect : map ∘∙ LongConnect.simple ≡ ShortConnect.simple
  connect = →∙Homogeneous≡ S.homogeneous (funExt connect-value)
