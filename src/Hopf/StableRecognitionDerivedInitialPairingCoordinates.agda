{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedInitialPairingCoordinates where

-- The ACTUAL page-zero product is put in the literal adjacent-fiber
-- coordinates.  Its source is DerivedInitialProduct.product; no claim
-- that the long-to-page map is judgmentally the identity is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionDerivedRestrictionOpaque as Opaque
import Hopf.StableRecognitionDerivedRestrictionCoordinates as Restriction
import Hopf.StableRecognitionDerivedShortDataCoherence as Data
import Hopf.StableRecognitionDerivedLongRelativePages as Pages
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedTowerPages as Tower
import Hopf.StableRecognitionWindowCoordinates as Window
import Hopf.StableRecognitionWhiteheadAdjacentCanonicalPairing as Adjacent

module At (B : Type) (F : B → Type) (M N a b k l w v : ℕ)
  (left-stage : suc w ≡ a) (right-stage : suc v ≡ b) where
  private
    c = a + b + zero
    m = k + l + zero + 3
    degree = suc (height (suc (suc k)) l)
    module P = Initial.At B F M N a b k l w v left-stage right-stage
    module O = Opaque.At B F M N zero a b k l w v left-stage right-stage
    module R = Restriction.Sections B F M N zero
    module D = Data.At B F M N w v k l
    module I = D.Into a b left-stage right-stage
    module W = Pages.Sections.At B F M zero a k
    module V = Pages.Sections.At B F N zero b l
    module T = Pages.Sections.At B F (M + N) zero c m
    module A = Adjacent.At B F M N w v zero k l

    Index : Type
    Index = ℕ × ℕ

    short : Index → LeftModule Integral.ℤRing ℓ-zero
    short (stage , loops) = R.short-at (M + N) stage loops

    output-path : Path Index (a + b , degree) (c , m)
    output-path i = Indices.product-stage zero a b i , Indices.product-degree zero k l i

  selected-adjacent : Bilinear {R = Integral.ℤRing}
    (R.short-at M a k) (R.short-at N b l) (R.short-at (M + N) (a + b) degree)
  selected-adjacent = ProductData.short-product (I.actual-data zero)

  -- This is the whole transported adjacent bilinear map, with both
  -- source stages and the sum target following the specified paths.
  adjacent-shape : PathP (λ i → Bilinear {R = Integral.ℤRing}
      (R.short-at M (left-stage i) k) (R.short-at N (right-stage i) l)
      (R.short-at (M + N) (left-stage i + right-stage i) degree))
    A.short-bilinear selected-adjacent
  adjacent-shape i = ProductData.short-product
    (subst2-filler (λ x y → R.Data x y k l) left-stage right-stage (D.positive-data zero) i)

  left-coordinate = W.middle-coordinate
  right-coordinate = V.middle-coordinate
  target-coordinate : LinearIso (R.short-at (M + N) (a + b) degree)
    (Tower.Sections.E B F (M + N) zero c m)
  target-coordinate = Window.compose
    (path-iso (cong short output-path)) (inverse T.middle-coordinate)

  opaque
    value : (x : fst (Tower.Sections.E B F M zero a k)) (y : fst (Tower.Sections.E B F N zero b l))
      → Bilinear.value P.product x y
        ≡ fst (LinearIso.forward target-coordinate)
          (Bilinear.value selected-adjacent
            (fst (LinearIso.forward left-coordinate) x)
            (fst (LinearIso.forward right-coordinate) y))
    value x y = O.initial-value x y
