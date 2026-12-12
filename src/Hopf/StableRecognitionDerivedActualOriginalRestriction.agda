{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedActualOriginalRestriction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Hopf.StableRecognitionDerivedIndices using (source-stage)
import Hopf.StableRecognitionWhiteheadActualFirstConnect as Comparison
import Hopf.StableRecognitionDerivedOriginalRestriction as Restriction

-- Only arithmetic stage coordinates remain arguments.  The geometric
-- original=canonical comparison is supplied for the entire family.
module At (B : Type) (F : B → Type) (M N s a b k l w v : ℕ)
  (left-stage : suc w ≡ source-stage s a)
  (right-stage : suc v ≡ source-stage s b) where
  private
    module R = Restriction.At B F M N s a b k l w v left-stage right-stage
      (λ z → Comparison.At.comparison (F z) M N (suc w) v s)

  open R using (initial; restriction; product; on-representatives; underlying-product) public
