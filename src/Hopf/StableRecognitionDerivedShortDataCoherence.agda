{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedShortDataCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionMappingCoefficients using (height)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
import Hopf.StableRecognitionWhiteheadActualFirstConnect as Comparison
import Hopf.StableRecognitionWhiteheadOriginalProductRestriction as Geometric
import Hopf.StableRecognitionDerivedRestrictionCoordinates as Restriction
import Hopf.StableRecognitionWhiteheadShortPairingCoherence as Short
import Hopf.StableRecognitionProjectionTransport as Projection

-- The positive-data and its two actual stage transports are exactly
-- those used by DerivedActualOriginalRestriction.  The projection
-- lemma compares entire transported records, so no restriction proof
-- is silently discarded by a judgmental irrelevance assumption.
module At (B : Type) (F : B → Type) (M N w v n m : ℕ) where
  private
    module R (s : ℕ) = Restriction.Sections B F M N s
    module G (s : ℕ) = Geometric.At B F M N w v s n m
      (λ z → Comparison.At.comparison (F z) M N (suc w) v s)
    module S = Short.At B F M N w v

  positive-data : (s : ℕ) → R.Data s (suc w) (suc v) n m
  positive-data s .ProductData.short-product = G.C.short-bilinear s
  positive-data s .ProductData.restrict-product = G.on-original-product s

  module Into (a b : ℕ) (left : suc w ≡ a) (right : suc v ≡ b) where
    actual-data : (s : ℕ) → R.Data s a b n m
    actual-data s = subst2 (λ A B → R.Data s A B n m) left right (positive-data s)

    private
      Index : Type
      Index = ℕ × ℕ

      path : Path Index (suc w , suc v) (a , b)
      path i = left i , right i

      module P (s t : ℕ) = Projection.At
        (λ i → R.Data s (fst i) (snd i) n m)
        (λ i → R.Data t (fst i) (snd i) n m)
        (λ i → Bilinear (R.short-at 0 M (fst i) n) (R.short-at 0 N (snd i) m)
          (R.short-at 0 (M + N) (fst i + snd i) (suc (height (suc (suc n)) m))))
        (λ i → ProductData.short-product) (λ i → ProductData.short-product)

    opaque
      short-product : (s t : ℕ)
        → ProductData.short-product (actual-data s) ≡ ProductData.short-product (actual-data t)
      short-product s t = P.compare s t path (positive-data s) (positive-data t)
        (S.bilinear-independent s t n m)
