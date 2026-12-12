{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageWindowLowerProducts where

-- The lc/cl entries after folding 2M to M are the SAME global finite
-- products.  Input maps retain the actual native/physical coordinate;
-- output maps retain both the column and the row arithmetic paths.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard; offset; Coordinates)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionDerivedPageProducts as Actual
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageProductCoordinates as Same
import Hopf.StableRecognitionFinitePageWindowPairing as Pairing
import Hopf.StableRecognitionActualPhysicalWindowPairing as Physical
import Hopf.StableRecognitionDerivedPhysicalWindowLowerProducts as Lower
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionOffsetWindowChoice as Choice
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Inverse
import Hopf.StableRecognitionGridOutgoingInto as Outgoing

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : suc s ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D) where
  private
    M = offset D
    h = suc s
    left-bound = ≤-trans (Same.left-total p q r u) total
    right-bound = ≤-trans (Same.right-total p q r u) total
    left = Coordinates.selected D (suc s) p q pages left-bound
    right = Coordinates.selected D (suc s) r u pages right-bound
    target = Coordinates.selected D (suc s) (p + r) (q + u) pages total
    left-large = Range.finite-native D (suc s) p q left pages left-bound
    right-large = Range.finite-native D (suc s) r u right pages right-bound
    module A = Physical.At B F M M s p q r u left right left-large right-large
    module L = Lower.At B F M M s (Actual.Sections.all-pages B F M M s)
      p q r u left right left-large right-large
    module O = Pairing.At B F D s pages p q r u total
    module P = Finite.At B F D
    module High = Grid.At B F (M + M)
    module I = Inverse.At B F M M
    module Changed = Choice.At B F (M + M) s (p + r) (q + u) A.target (Shift.shift M target)
    module Current = Products.At B F D s (<-weaken pages)
    module Out = Outgoing.Over Integral.ℤRing
    a1 = Range.shift-preserves h (Coordinates.a left) left-large
    b1 = Range.shift-preserves h (Coordinates.a right) right-large
    a2 = Range.shift-preserves h (h + Coordinates.a left) a1
    b2 = Range.shift-preserves h (h + Coordinates.a right) b1

  module Left (v : ℕ) (row : v + suc s ≡ q)
    (product-bound : ((p + suc (suc s)) + r) + (v + u) ≤ guard D) where
    private
      module R = L.Left v row
      module S = Same.At B F D s (<-weaken pages) (p + suc (suc s)) v r u product-bound
        (Coordinates.outgoing left v row) (Coordinates.center right) a2 b1

    input = R.input
    input-positive = R.input-value
    column = R.column
    target-row = R.target-row
    output = Out.into s (P.page s) (p + r) (q + u) ((p + suc (suc s)) + r) (v + u) column target-row

    value : ∀ x y → Bilinear.value (SignedPairing.lower-center O.pairing) (fst input x) y
      ≡ fst output (Bilinear.value (Current.products (p + suc (suc s)) v r u product-bound) x y)
    value x y = cong (fst (Grid.G.outgoing-map s (I.map s) (p + r) (q + u)))
        (Changed.lower-value (Bilinear.value (SignedPairing.lower-center A.pairing) (fst input x) y)
          ∙ R.value x y)
      ∙ Out.natural s (High.page s) (P.page s) (I.map s) (p + r) (q + u)
        ((p + suc (suc s)) + r) (v + u) column target-row _
      ∙ cong (fst output) (S.value x y)

  module Right (v : ℕ) (row : v + suc s ≡ u)
    (product-bound : (p + (r + suc (suc s))) + (q + v) ≤ guard D) where
    private
      module R = L.Right v row
      module S = Same.At B F D s (<-weaken pages) p q (r + suc (suc s)) v product-bound
        (Coordinates.center left) (Coordinates.outgoing right v row) a1 b2

    input = R.input
    input-positive = R.input-value
    column = R.column
    target-row = R.target-row
    output = Out.into s (P.page s) (p + r) (q + u) (p + (r + suc (suc s))) (q + v) column target-row

    value : ∀ x y → Bilinear.value (SignedPairing.center-lower O.pairing) x (fst input y)
      ≡ fst output (Bilinear.value (Current.products p q (r + suc (suc s)) v product-bound) x y)
    value x y = cong (fst (Grid.G.outgoing-map s (I.map s) (p + r) (q + u)))
        (Changed.lower-value (Bilinear.value (SignedPairing.center-lower A.pairing) x (fst input y))
          ∙ R.value x y)
      ∙ Out.natural s (High.page s) (P.page s) (I.map s) (p + r) (q + u)
        (p + (r + suc (suc s))) (q + v) column target-row _
      ∙ cong (fst output) (S.value x y)
