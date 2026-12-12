{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedOriginalRestriction where

-- Actual consumption of the original-product restriction theorem.
-- The two displayed successor equalities are only stage coordinates;
-- the displayed geometric input is the original=one-sided comparison.
-- Its unconditional actual instance is supplied by the geometry branch.
-- All E/Z coordinates and representatives are constructed here.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index)
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Original
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Canonical
import Hopf.StableRecognitionWhiteheadOriginalProductRestriction as Geometric
import Hopf.StableRecognitionDerivedRestrictionCoordinates as Coordinates
import Hopf.StableRecognitionDerivedCycleProducts as Cycles
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)

module At (B : Type) (F : B → Type) (M N s a b k l w v : ℕ)
  (left-stage : suc w ≡ source-stage s a)
  (right-stage : suc v ≡ source-stage s b)
  (comparison : (z : B)
    → Original.At.relative-pairing (F z) M N (suc w) (suc v) (suc s)
      ≡ Canonical.First.pairing (F z) M N (suc w) v s) where
  private
    module R = Coordinates.Sections B F M N s
    module G = Geometric.At B F M N w v s (homotopy-index s k) (homotopy-index s l) comparison
    module C = Cycles.At B F M N s a b k l

    positive-data : R.Data (suc w) (suc v) (homotopy-index s k) (homotopy-index s l)
    positive-data .ProductData.short-product = G.C.short-bilinear
    positive-data .ProductData.restrict-product = G.on-original-product

    actual-data : R.Data (source-stage s a) (source-stage s b) (homotopy-index s k) (homotopy-index s l)
    actual-data = subst2 (λ A B → R.Data A B (homotopy-index s k) (homotopy-index s l))
      left-stage right-stage positive-data

    module Result = R.At a b k l actual-data

  initial : C.InitialProduct
  initial = Result.initial

  restriction : C.Restriction initial
  restriction = Result.restriction

  product = Result.product
  on-representatives = Result.on-representatives
  underlying-product = Result.underlying-product
