{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageProductCoordinates where

-- Any exact positive native coordinates compute the SAME previously
-- defined finite fixed-offset product.  This is used to compare the
-- seven window entries with the one global physical product family.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionDerivedPageProducts as Actual
import Hopf.StableRecognitionDerivedPhysicalPageProducts as Physical
import Hopf.StableRecognitionFinitePageProducts as Finite
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Inverse

private
  shuffle-total : (p q r u : ℕ) → (p + q) + (r + u) ≡ (p + r) + (q + u)
  shuffle-total p q r u = solveℕ!

left-total : (p q r u : ℕ) → p + q ≤ (p + r) + (q + u)
left-total p q r u = subst (p + q ≤_) (shuffle-total p q r u) ≤SumLeft

right-total : (p q r u : ℕ) → r + u ≤ (p + r) + (q + u)
right-total p q r u = subst (r + u ≤_) (shuffle-total p q r u) ≤SumRight

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : s ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D)
  (c : Coordinates (offset D) s p q) (d : Coordinates (offset D) s r u)
  (left-large : 3 ≤ Coordinates.a c) (right-large : 3 ≤ Coordinates.a d) where
  private
    M = offset D
    family = Actual.Sections.all-pages B F M M s
    module P = Physical.Over B F M M s family
    module Here = P.At p q r u c d left-large right-large
    module I = Inverse.At B F M M
    module Final = Finite.At B F D s pages
    left-bound = ≤-trans (left-total p q r u) total
    right-bound = ≤-trans (right-total p q r u) total
    left = Coordinates.selected D s p q pages left-bound
    right = Coordinates.selected D s r u pages right-bound
    left-good = Range.finite-native D s p q left pages left-bound
    right-good = Range.finite-native D s r u right pages right-bound

  value : ∀ x y → fst (I.map s (p + r) (q + u)) (Bilinear.value Here.product x y)
    ≡ Bilinear.value (Final.products p q r u total) x y
  value x y = cong (fst (I.map s (p + r) (q + u)))
    (cong (λ product → Bilinear.value product x y)
      (P.Independence.coordinates p q r u c left d right left-large left-good right-large right-good))
