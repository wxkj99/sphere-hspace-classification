{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPhysicalWindowLowerProducts where

-- The lc/cl entries of the same seven-window pairing are the same
-- physical product family, in its specified outgoing coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Tactics.NatSolver
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPageProductFamily as Family
import Hopf.StableRecognitionDerivedTowerPages as Tower
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedPhysicalPageProducts as Products
import Hopf.StableRecognitionDerivedPhysicalWindowPairing as Pairing
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionOffsetWindowLowerCoordinates as Lower
import Hopf.StableRecognitionPhysicalCoordinateRectangle as Rectangle
import Hopf.StableRecognitionGridOutgoingInto as Outgoing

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
    module A = Pairing.At B F M N s family p q r u left right left-large right-large
    module W = Grid.At.Step B F M s p q left
    module V = Grid.At.Step B F N s r u right
    module T = Grid.At.Step B F (M + N) s (p + r) (q + u) A.target
    module WP = Grid.At B F M
    module VP = Grid.At B F N
    module TP = Grid.At B F (M + N)
    module TM = Tower.Sections B F (M + N)
    module Rect = Rectangle.At B F (M + N) s
    module Out = Outgoing.Over Integral.ℤRing
    a1 = Range.shift-preserves I.h a left-large
    b1 = Range.shift-preserves I.h b right-large
    a2 = Range.shift-preserves I.h (I.h + a) a1
    b2 = Range.shift-preserves I.h (I.h + b) b1

  module Left (v : ℕ) (row : v + suc s ≡ q) where
    column : (p + suc (suc s)) + r ≡ (p + r) + suc (suc s)
    column = solveℕ!

    target-row : (v + u) + suc s ≡ q + u
    target-row = arithmetic v u s ∙ cong (_+ u) row
      where
      arithmetic : ∀ v u s → (v + u) + suc s ≡ (v + suc s) + u
      arithmetic v u s = solveℕ!

    private
      lc = Coordinates.outgoing left v row
      rc = Coordinates.center right
      tc = Coordinates.outgoing A.target (v + u) target-row
      module L = Lower.At B F M s p q left v row
      module O = Lower.At B F (M + N) s (p + r) (q + u) A.target (v + u) target-row
      module P = Products.Over.At B F M N s family (p + suc (suc s)) v r u lc rc a2 b1
      native = ProductData.short-product (family (I.h + (I.h + a)) (I.h + b) k (suc l) a2 b1)
      raw : (x : fst (WP.page s (p + suc (suc s)) v)) (y : fst (VP.page s r u))
        → fst (TM.E s (Coordinates.a P.output) (Coordinates.k P.output))
      raw x y = Bilinear.value native (fst (LinearIso.forward P.left-coordinate) x)
        (fst (LinearIso.forward P.right-coordinate) y)

    input : LeftModuleHom (WP.page s (p + suc (suc s)) v) (Window.lower W.Concrete.actual-window)
    input = compLeftModuleHom (LinearIso.forward L.native) (LinearIso.backward W.lower-coordinate)

    input-value : ∀ x → fst input x ≡ fst (LinearIso.backward L.positive) x
    input-value = L.actual-to-lower

    output = Out.into s (TP.page s) (p + r) (q + u) ((p + suc (suc s)) + r) (v + u) column target-row

    positive-value : ∀ x y
      → Bilinear.value (SignedPairing.lower-center A.pairing)
          (fst (LinearIso.backward L.positive) x) y
        ≡ fst output (Bilinear.value P.product x y)
    positive-value x y =
      cong (λ z → fst (LinearIso.backward T.lower-coordinate)
        (fst (LinearIso.forward (path-iso (cong₂ (TM.E s) I.lc-stage I.lc-degree)))
          (Bilinear.value native z (fst (LinearIso.forward P.right-coordinate) y))))
        (L.forward x)
      ∙ O.backward _
      ∙ cong (fst (LinearIso.backward O.positive))
        (Rect.on-native P.output tc (λ i → column i , v + u) I.lc-stage I.lc-degree (raw x y))

    value : ∀ x y → Bilinear.value (SignedPairing.lower-center A.pairing) (fst input x) y
      ≡ fst output (Bilinear.value P.product x y)
    value x y = cong (λ z → Bilinear.value (SignedPairing.lower-center A.pairing) z y) (input-value x)
      ∙ positive-value x y

  module Right (v : ℕ) (row : v + suc s ≡ u) where
    column : p + (r + suc (suc s)) ≡ (p + r) + suc (suc s)
    column = solveℕ!

    target-row : (q + v) + suc s ≡ q + u
    target-row = arithmetic q v s ∙ cong (q +_) row
      where
      arithmetic : ∀ q v s → (q + v) + suc s ≡ q + (v + suc s)
      arithmetic q v s = solveℕ!

    private
      lc = Coordinates.center left
      rc = Coordinates.outgoing right v row
      tc = Coordinates.outgoing A.target (q + v) target-row
      module R = Lower.At B F N s r u right v row
      module O = Lower.At B F (M + N) s (p + r) (q + u) A.target (q + v) target-row
      module P = Products.Over.At B F M N s family p q (r + suc (suc s)) v lc rc a1 b2
      native = ProductData.short-product (family (I.h + a) (I.h + (I.h + b)) (suc k) l a1 b2)

      raw : (x : fst (WP.page s p q)) (y : fst (VP.page s (r + suc (suc s)) v))
        → fst (TM.E s (Coordinates.a P.output) (Coordinates.k P.output))
      raw x y = Bilinear.value native (fst (LinearIso.forward P.left-coordinate) x)
        (fst (LinearIso.forward P.right-coordinate) y)

    input : LeftModuleHom (VP.page s (r + suc (suc s)) v) (Window.lower V.Concrete.actual-window)
    input = compLeftModuleHom (LinearIso.forward R.native) (LinearIso.backward V.lower-coordinate)

    input-value : ∀ x → fst input x ≡ fst (LinearIso.backward R.positive) x
    input-value = R.actual-to-lower

    output = Out.into s (TP.page s) (p + r) (q + u) (p + (r + suc (suc s))) (q + v) column target-row

    positive-value : ∀ x y
      → Bilinear.value (SignedPairing.center-lower A.pairing) x
          (fst (LinearIso.backward R.positive) y)
        ≡ fst output (Bilinear.value P.product x y)
    positive-value x y =
      cong (λ z → fst (LinearIso.backward T.lower-coordinate)
        (fst (LinearIso.forward (path-iso (cong₂ (TM.E s) I.cl-stage I.cl-degree)))
          (Bilinear.value native (fst (LinearIso.forward P.left-coordinate) x) z)))
        (R.forward y)
      ∙ O.backward _
      ∙ cong (fst (LinearIso.backward O.positive))
        (Rect.on-native P.output tc (λ i → column i , q + v) I.cl-stage I.cl-degree (raw x y))

    value : ∀ x y → Bilinear.value (SignedPairing.center-lower A.pairing) x (fst input y)
      ≡ fst output (Bilinear.value P.product x y)
    value x y = cong (Bilinear.value (SignedPairing.center-lower A.pairing) x) (input-value y)
      ∙ positive-value x y
