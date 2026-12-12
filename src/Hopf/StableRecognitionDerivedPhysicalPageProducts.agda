{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPhysicalPageProducts where

-- A specified actual native product family is evaluated in physical
-- bidegrees using its three genuine coordinates.  The fixed-offset
-- product is then postcomposed with the SAME global inverse grid map.
-- This module does not manufacture a missing native family.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Tactics.NatSolver
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionSignedPairingPrecompose using (precompose)
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPageProductFamily as Native
import Hopf.StableRecognitionDerivedPairingCoordinates as Product
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionOffsetCoordinateDecision as Decision
import Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid as Inverse
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionDerivedFinitePages as Finite

module Over (B : Type) (F : B → Type) (M N s : ℕ)
  (family : Native.Sections.Family B F M N s) where
  private
    module P = Physical.Sections B F

  module At (p q r u : ℕ) (c : Coordinates M s p q) (d : Coordinates N s r u)
    (left-large : 3 ≤ Coordinates.a c) (right-large : 3 ≤ Coordinates.a d) where
    output : Coordinates (M + N) s (p + r) (q + u)
    output = Product.product-coordinates c d

    left-coordinate = P.coordinate c
    right-coordinate = P.coordinate d
    target-coordinate = P.coordinate output

    private
      native = ProductData.short-product
        (family (Coordinates.a c) (Coordinates.a d) (Coordinates.k c) (Coordinates.k d)
          left-large right-large)

    product : Bilinear {R = Integral.ℤRing}
      (P.page M s p q) (P.page N s r u) (P.page (M + N) s (p + r) (q + u))
    product = postcompose
      (precompose native (LinearIso.forward left-coordinate) (LinearIso.forward right-coordinate))
      (LinearIso.backward target-coordinate)

    value : ∀ x y → fst (LinearIso.forward target-coordinate) (Bilinear.value product x y)
      ≡ Bilinear.value native (fst (LinearIso.forward left-coordinate) x)
        (fst (LinearIso.forward right-coordinate) y)
    value x y = LinearIso.section target-coordinate _

  module Independence (p q r u : ℕ) where
    private
      LeftGood = Σ[ c ∈ Coordinates M s p q ] (3 ≤ Coordinates.a c)
      RightGood = Σ[ d ∈ Coordinates N s r u ] (3 ≤ Coordinates.a d)
      at : LeftGood → RightGood → Bilinear {R = Integral.ℤRing}
        (P.page M s p q) (P.page N s r u) (P.page (M + N) s (p + r) (q + u))
      at x y = At.product p q r u (fst x) (fst y) (snd x) (snd y)

    coordinates : (c c' : Coordinates M s p q) (d d' : Coordinates N s r u)
      (lc : 3 ≤ Coordinates.a c) (lc' : 3 ≤ Coordinates.a c')
      (rd : 3 ≤ Coordinates.a d) (rd' : 3 ≤ Coordinates.a d')
      → At.product p q r u c d lc rd ≡ At.product p q r u c' d' lc' rd'
    coordinates c c' d d' lc lc' rd rd' = cong₂ at
      (Σ≡Prop (λ _ → isProp≤) (Decision.is-prop c c'))
      (Σ≡Prop (λ _ → isProp≤) (Decision.is-prop d d'))

private
  shuffle-total : (p q r u : ℕ) → (p + q) + (r + u) ≡ (p + r) + (q + u)
  shuffle-total p q r u = solveℕ!

  left-total : (p q r u : ℕ) → p + q ≤ (p + r) + (q + u)
  left-total p q r u = subst (p + q ≤_) (shuffle-total p q r u) ≤SumLeft

  right-total : (p q r u : ℕ) → r + u ≤ (p + r) + (q + u)
  right-total p q r u = subst (r + u ≤_) (shuffle-total p q r u) ≤SumRight

module Bounded (B : Type) (F : B → Type) (D s : ℕ) (pages : s ≤ guard D)
  (family : Native.Sections.Family B F (offset D) (offset D) s) where
  private
    M = offset D
    module P = Finite.At B F D
    module H = Physical.Sections B F
    module I = Inverse.At B F M M
    module N = Over B F M M s family

  module At (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D) where
    private
      left-bound = ≤-trans (left-total p q r u) total
      right-bound = ≤-trans (right-total p q r u) total
      left = Coordinates.selected D s p q pages left-bound
      right = Coordinates.selected D s r u pages right-bound
      module Selected = N.At p q r u left right
        (Range.finite-native D s p q left pages left-bound)
        (Range.finite-native D s r u right pages right-bound)

    lifted-product : Bilinear {R = Integral.ℤRing}
      (P.page s p q) (P.page s r u) (H.page (M + M) s (p + r) (q + u))
    lifted-product = Selected.product

    product : Bilinear {R = Integral.ℤRing}
      (P.page s p q) (P.page s r u) (P.page s (p + r) (q + u))
    product = postcompose lifted-product (I.map s (p + r) (q + u))

    value : ∀ x y → Bilinear.value product x y
      ≡ fst (I.map s (p + r) (q + u)) (Bilinear.value lifted-product x y)
    value x y = refl

  products : (p q r u : ℕ) → (p + r) + (q + u) ≤ guard D
    → Bilinear {R = Integral.ℤRing} (P.page s p q) (P.page s r u) (P.page s (p + r) (q + u))
  products = At.product
