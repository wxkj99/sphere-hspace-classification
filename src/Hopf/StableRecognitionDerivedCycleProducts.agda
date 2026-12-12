{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedCycleProducts where

-- The actual long-relative product descends to the actual flat cycle
-- modules as soon as its restriction is the one initial-page product.
-- All covering maps and their faithfulness are already constructed;
-- the geometric restriction equation remains an explicit obligation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionDerivedIndices using (triangle)
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeCycleCover as Cover
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw
import Hopf.StableRecognitionSubmoduleProduct as Lifted

module At (B : Type) (F : B → Type) (M N s a b k l : ℕ) where
  private
    c = a + b + triangle s
    m = k + l + s + 3
    module WM = Bridge.Sections B F M
    module VM = Bridge.Sections B F N
    module TM = Bridge.Sections B F (M + N)
    module W = WM.At s a k
    module V = VM.At s b l
    module T = TM.At s c m
    raw = Raw.Sections.Product.product B F M N s a b k l

  InitialProduct : Type
  InitialProduct = Bilinear (WM.Root.Raw.Middle s a k) (VM.Root.Raw.Middle s b l)
    (TM.Root.Raw.Middle s c m)

  Restriction : InitialProduct → Type
  Restriction initial = ∀ x y → fst (fst T.representative (Bilinear.value raw x y))
    ≡ Bilinear.value initial (fst (fst W.representative x)) (fst (fst V.representative y))

  module FromInitial (initial : InitialProduct) (restriction : Restriction initial) where
    private
      module Result = Lifted.FromRestriction W.representative (Cover.At.onto B F M s a k)
        V.representative (Cover.At.onto B F N s b l) T.representative
        W.Page.Z.inclusion V.Page.Z.inclusion T.Page.Z.inclusion
        (λ x y p → T.Page.Z.path p) raw initial restriction

    product : Bilinear W.Page.Z.module-of V.Page.Z.module-of T.Page.Z.module-of
    product = Result.product

    on-representatives : ∀ x y → Bilinear.value product
      (fst W.representative x) (fst V.representative y)
      ≡ fst T.representative (Bilinear.value raw x y)
    on-representatives = Result.on-representatives

    underlying-product : ∀ x y → fst (Bilinear.value product x y)
      ≡ Bilinear.value initial (fst x) (fst y)
    underlying-product = Result.underlying-product
