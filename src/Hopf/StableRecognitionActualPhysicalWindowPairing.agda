{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionActualPhysicalWindowPairing where

-- Unconditional physical signed windows and H = next, from the actual
-- recursive native family.  All coordinates in the quotient formula
-- are the chosen window/next coordinates, not arbitrary equivalences.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPageProducts as Actual
import Hopf.StableRecognitionDerivedPhysicalPageProducts as Products
import Hopf.StableRecognitionDerivedPhysicalWindowPairing as Window
import Hopf.StableRecognitionDerivedPhysicalWindowCoordinates as Position
import Hopf.StableRecognitionDerivedPairingCoordinates as Pair
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionPhysicalProductCoordinates as Triangle
import Hopf.StableRecognitionSignedPairingPrecompose as Pre

module At (B : Type) (F : B → Type) (M N s : ℕ)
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
    module R = Window.At B F M N s (Actual.Sections.all-pages B F M N s)
      p q r u left right left-large right-large
    module Nxt = Products.Over.At B F M N (suc s) (Actual.Sections.all-pages B F M N (suc s))
      p q r u left right left-large right-large
    module Native = Actual.Sections.Native B F M N s a b k l left-large right-large
    module NativeNext = Actual.Sections.At B F M N (suc s) a b k l left-large right-large
    module WH = InducedWindow W.Concrete.to-native
    module VH = InducedWindow V.Concrete.to-native
    module Tri = Triangle.At B F (M + N) (suc s)

  target = C.target
  pairing = R.pairing
  center-value = R.center-value

  private
    module H = FromSigned pairing

  next-product : Bilinear {R = Integral.ℤRing}
    (Homology.H-module W.Concrete.actual-window) (Homology.H-module V.Concrete.actual-window)
    (Grid.At.page B F (M + N) (suc s) (p + r) (q + u))
  next-product = Pre.precompose Nxt.product
    (LinearIso.forward W.next-page-coordinates) (LinearIso.forward V.next-page-coordinates)

  homology-is-next : (x : Homology.H W.Concrete.actual-window) (y : Homology.H V.Concrete.actual-window)
    → fst (LinearIso.forward T.next-page-coordinates) (Bilinear.value H.homology-product x y)
      ≡ Bilinear.value next-product x y
  homology-is-next x y = R.homology-value x y
    ∙ cong (fst (LinearIso.backward T.next-coordinate))
      (Native.homology-is-next (fst WH.homology-map x) (fst VH.homology-map y))
    ∙ Tri.triangle (Pair.product-coordinates left right) C.target I.next-stage I.next-degree
      (Bilinear.value NativeNext.product (fst WH.homology-map x) (fst VH.homology-map y))
    ∙ cong (fst (LinearIso.backward Nxt.target-coordinate))
      (cong₂ (Bilinear.value NativeNext.product)
        (sym (LinearIso.section W.next-coordinate (fst WH.homology-map x)))
        (sym (LinearIso.section V.next-coordinate (fst VH.homology-map y))))
