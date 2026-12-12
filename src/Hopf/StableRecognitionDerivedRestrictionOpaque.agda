{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRestrictionOpaque where

-- Keep the checked geometric construction opaque when specializing the
-- page number to zero.  All original representative/value equations
-- are retained; this changes evaluation strategy, not any product.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (source-stage; triangle)
import Hopf.StableRecognitionDerivedActualOriginalRestriction as Original
import Hopf.StableRecognitionDerivedCycleProducts as Cycles
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw

module At (B : Type) (F : B → Type) (M N s a b k l w v : ℕ)
  (left-stage : suc w ≡ source-stage s a)
  (right-stage : suc v ≡ source-stage s b) where
  private
    module R = Original.At B F M N s a b k l w v left-stage right-stage
    module C = Cycles.At B F M N s a b k l
    module W = Bridge.Sections.At B F M s a k
    module V = Bridge.Sections.At B F N s b l
    module T = Bridge.Sections.At B F (M + N) s (a + b + triangle s) (k + l + s + 3)
    raw = Raw.Sections.Product.product B F M N s a b k l

  abstract
    initial : C.InitialProduct
    initial = R.initial

    restriction : C.Restriction initial
    restriction = R.restriction

    initial-value : ∀ x y → Bilinear.value initial x y ≡ Bilinear.value R.initial x y
    initial-value x y = refl

    product : Bilinear W.Page.Z.module-of V.Page.Z.module-of T.Page.Z.module-of
    product = R.product

    on-representatives : ∀ x y → Bilinear.value product
      (fst W.representative x) (fst V.representative y)
      ≡ fst T.representative (Bilinear.value raw x y)
    on-representatives = R.on-representatives

    underlying-product : ∀ x y → fst (Bilinear.value product x y)
      ≡ Bilinear.value initial (fst x) (fst y)
    underlying-product = R.underlying-product
