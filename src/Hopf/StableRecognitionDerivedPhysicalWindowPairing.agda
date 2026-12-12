{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPhysicalWindowPairing where

-- The SAME seven native products are carried to actual physical
-- first-quadrant windows.  The induced quotient product retains its
-- complete coordinate formula, including all three homology maps.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPageProductFamily as Family
import Hopf.StableRecognitionDerivedPageWindowPairing as Native
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedPhysicalPageProducts as Products
import Hopf.StableRecognitionDerivedPhysicalWindowCoordinates as Position
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionDerivedPairingCoordinates as Pair
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionSignedPairingPrecompose as Pre
import Hopf.StableRecognitionSignedPairingPostcompose as Post
import Hopf.StableRecognitionPhysicalProductCoordinates as Triangle

module At (B : Type) (F : B → Type) (M N s : ℕ)
  (family : Family.Sections.Family B F M N s)
  (p q r u : ℕ) (left : Coordinates M (suc s) p q) (right : Coordinates N (suc s) r u)
  (left-large : 3 ≤ Coordinates.a left) (right-large : 3 ≤ Coordinates.a right) where
  private
    a = Coordinates.a left
    b = Coordinates.a right
    k = Coordinates.k left
    l = Coordinates.k right
    module I = Indices.Window s a b k l
    module C = Position.At left right
    module W = Grid.At.Step B F M s p q left
    module V = Grid.At.Step B F N s r u right
    module T = Grid.At.Step B F (M + N) s (p + r) (q + u) C.target
    module Actual = Native.At B F M N s family a b k l left-large right-large
    module Pull = Pre.At Actual.pairing W.Concrete.to-native V.Concrete.to-native
    module Push = Post.At Pull.pairing T.Concrete.from-native
    module NativeH = FromSigned Actual.pairing
    module PulledH = FromSigned Pull.pairing
    module WH = InducedWindow W.Concrete.to-native
    module VH = InducedWindow V.Concrete.to-native
    module TH = InducedWindow T.Concrete.from-native
    module Center = Products.Over.At B F M N s family p q r u
      (Coordinates.center left) (Coordinates.center right)
      (Range.shift-preserves I.h a left-large) (Range.shift-preserves I.h b right-large)
    module Tri = Triangle.At B F (M + N) s

  target = C.target

  pairing : SignedPairing W.Concrete.actual-window V.Concrete.actual-window T.Concrete.actual-window
  pairing = Push.pairing

  private
    module ActualH = FromSigned pairing

  center-value : ∀ x y → Bilinear.value (SignedPairing.center-center pairing) x y
    ≡ Bilinear.value Center.product x y
  center-value x y = Tri.triangle (Pair.product-coordinates (Coordinates.center left) (Coordinates.center right))
    (Coordinates.center C.target) I.cc-stage I.cc-degree _

  homology-value : (x : Homology.H W.Concrete.actual-window) (y : Homology.H V.Concrete.actual-window)
    → fst (LinearIso.forward T.next-page-coordinates) (Bilinear.value ActualH.homology-product x y)
      ≡ fst (LinearIso.backward T.next-coordinate)
        (Bilinear.value NativeH.homology-product (fst WH.homology-map x) (fst VH.homology-map y))
  homology-value x y = cong (fst (LinearIso.forward T.next-page-coordinates))
      (sym (Push.homology-square x y))
    ∙ cong (λ z → fst (LinearIso.forward T.next-page-coordinates) (fst TH.homology-map z))
      (sym (Pull.homology-square x y))
    ∙ cong (fst (LinearIso.backward T.next-coordinate))
      (LinearIso.section T.Concrete.homology-coordinates
        (Bilinear.value NativeH.homology-product (fst WH.homology-map x) (fst VH.homology-map y)))
