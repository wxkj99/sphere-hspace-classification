{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageWindowLowerProductsBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard; offset)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageWindowPairing as Original
import Hopf.StableRecognitionFinitePageWindowPairingBounds as Bounds
import Hopf.StableRecognitionFinitePageWindowBoundsValues as Values
import Hopf.StableRecognitionFinitePageWindowLowerProducts as Lower
import Hopf.StableRecognitionOffsetWindowLowerCoordinates as CoordinatesLower

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : suc s ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D)
  (left-total : p + q ≤ guard D) (right-total : r + u ≤ guard D) where
  private
    module P = Finite.At B F D
    module W = P.Step s p q pages left-total
    module V = P.Step s r u pages right-total
    module C = Bounds.At B F D s pages p q r u total left-total right-total
    module O = Original.At B F D s pages p q r u total
    module H = Lower.At B F D s pages p q r u total
    module E = Values.At B F D s pages p q r u total left-total right-total
    module Current = Products.At B F D s (<-weaken pages)

  module Left (v : ℕ) (row : v + suc s ≡ q)
    (product-bound : ((p + suc (suc s)) + r) + (v + u) ≤ guard D) where
    private
      module L = H.Left v row product-bound
      module N = CoordinatesLower.At B F (offset D) s p q W.next-position v row

    input : LeftModuleHom (P.page s (p + suc (suc s)) v) (Window.lower W.Concrete.actual-window)
    input = compLeftModuleHom (LinearIso.forward (P.coordinate (Coordinates.outgoing W.next-position v row)))
      (LinearIso.backward W.lower-coordinate)

    input-positive : ∀ x → fst input x ≡ fst (LinearIso.backward N.positive) x
    input-positive = N.actual-to-lower

    output = L.output
    column = L.column
    target-row = L.target-row

    value : ∀ x y → Bilinear.value (SignedPairing.lower-center C.pairing) (fst input x) y
      ≡ fst output (Bilinear.value (Current.products (p + suc (suc s)) v r u product-bound) x y)
    value x y = E.lower-center (fst input x) y
      ∙ cong (λ z → Bilinear.value (SignedPairing.lower-center O.pairing) z y)
        (input-positive x ∙ sym (L.input-positive x))
      ∙ L.value x y

  module Right (v : ℕ) (row : v + suc s ≡ u)
    (product-bound : (p + (r + suc (suc s))) + (q + v) ≤ guard D) where
    private
      module L = H.Right v row product-bound
      module N = CoordinatesLower.At B F (offset D) s r u V.next-position v row

    input : LeftModuleHom (P.page s (r + suc (suc s)) v) (Window.lower V.Concrete.actual-window)
    input = compLeftModuleHom (LinearIso.forward (P.coordinate (Coordinates.outgoing V.next-position v row)))
      (LinearIso.backward V.lower-coordinate)

    input-positive : ∀ x → fst input x ≡ fst (LinearIso.backward N.positive) x
    input-positive = N.actual-to-lower

    output = L.output
    column = L.column
    target-row = L.target-row

    value : ∀ x y → Bilinear.value (SignedPairing.center-lower C.pairing) x (fst input y)
      ≡ fst output (Bilinear.value (Current.products p q (r + suc (suc s)) v product-bound) x y)
    value x y = E.center-lower x (fst input y)
      ∙ cong (Bilinear.value (SignedPairing.center-lower O.pairing) x)
        (input-positive y ∙ sym (L.input-positive y))
      ∙ L.value x y
