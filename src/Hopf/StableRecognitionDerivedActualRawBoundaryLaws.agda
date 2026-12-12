{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedActualRawBoundaryLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Hopf.StableRecognitionDerivedIndices using (source-stage; triangle)
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedRawLeibniz as Actual
import Hopf.StableRecognitionDerivedGeometricProducts as Products
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as Signed

private
  positive-shape : (a : ℕ) → 3 ≤ a → suc (predℕ a) ≡ a
  positive-shape zero large = Empty.rec (¬-<-zero large)
  positive-shape (suc a) large = refl

-- The finite-offset guard proves this stable native subfamily.  The
-- original integral groups still retain all three actual signs.
module EquationAt (B : Type) (F : B → Type) (M N s a b k l c d : ℕ)
  (center-stage : a + b + triangle s ≡ c)
  (center-degree : suc k + suc l + s + 3 ≡ suc d)
  (left-stage : (suc s + a) + b + triangle s ≡ suc s + c)
  (left-degree : k + suc l + s + 3 ≡ d)
  (right-stage : a + (suc s + b) + triangle s ≡ suc s + c)
  (right-degree : suc k + l + s + 3 ≡ d)
  (left-large : 3 ≤ a) (right-large : 3 ≤ b) where
  private
    w = predℕ (source-stage s a)
    v = predℕ (source-stage s b)
    left-positive = positive-shape (source-stage s a) (Range.source-large s a left-large)
    right-positive = positive-shape (source-stage s b) (Range.source-large s b right-large)
    range : 3 ≤ suc w + suc v
    range = subst (3 ≤_) (sym (cong₂ _+_ left-positive right-positive))
      (≤-trans (Range.source-large s a left-large) ≤SumLeft)
    module Result = Actual.At B F M N s a b k l c d
      center-stage center-degree left-stage left-degree right-stage right-degree
      w v left-positive right-positive range

  open Result public using (signs; leibniz)

module At (B : Type) (F : B → Type) (M N s a b k l : ℕ)
  (left-large : 3 ≤ a) (right-large : 3 ≤ b) where
  private
    module I = Indices.Window s a b k l
    module P = Products.At B F M N s a b k l
    left-shift = Range.shift-preserves I.h a left-large
    right-shift = Range.shift-preserves I.h b right-large

    module Middle = EquationAt B F M N s (I.h + a) (I.h + b) k l
      (I.h + I.c) I.m I.cc-stage I.cc-degree I.lc-stage I.lc-degree I.cl-stage I.cl-degree
      left-shift right-shift
    module Left = EquationAt B F M N s a (I.h + b) (suc k) l
      I.c (suc I.m) I.uc-stage I.uc-degree I.cc-stage I.cc-degree I.ul-stage I.ul-degree
      left-large right-shift
    module Right = EquationAt B F M N s (I.h + a) b k (suc l)
      I.c (suc I.m) I.cu-stage I.cu-degree I.lu-stage I.lu-degree I.cc-stage I.cc-degree
      left-shift right-large

  laws : P.RawBoundaryLaws
  laws .Signed.RawLaws.leibniz-signs = Middle.signs
  laws .Signed.RawLaws.left-signs = Left.signs
  laws .Signed.RawLaws.right-signs = Right.signs
  laws .Signed.RawLaws.leibniz = Middle.leibniz
  laws .Signed.RawLaws.boundary-left = Left.leibniz
  laws .Signed.RawLaws.boundary-right = Right.leibniz
