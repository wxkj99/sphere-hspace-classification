{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageWindowBoundsValues where

-- Changing the bound witnesses transports the whole signed package.
-- Its lc/cl underlying values are unchanged; all four module carriers
-- in these two formulas are independent of those witnesses.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionFinitePageProductCoordinates as Totals
import Hopf.StableRecognitionFinitePageWindowPairing as Original
import Hopf.StableRecognitionFinitePageWindowPairingBounds as Bounds

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : suc s ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D)
  (left-total : p + q ≤ guard D) (right-total : r + u ≤ guard D) where
  private
    module P = Finite.At B F D
    module Current = Products.At B F D s (<-weaken pages)
    module Next = Products.At B F D (suc s) pages
    module T = P.Step s (p + r) (q + u) pages total
    module O = Original.At B F D s pages p q r u total
    module C = Bounds.At B F D s pages p q r u total left-total right-total
    module W (left : p + q ≤ guard D) = P.Step s p q pages left
    module V (right : r + u ≤ guard D) = P.Step s r u pages right

    Data : (left : p + q ≤ guard D) (right : r + u ≤ guard D) → Type
    Data left right = Σ[ pairing ∈ SignedPairing
        (W.Concrete.actual-window left) (V.Concrete.actual-window right) T.Concrete.actual-window ]
      ((∀ x y → Bilinear.value (SignedPairing.center-center pairing) x y
          ≡ Bilinear.value (Current.products p q r u total) x y)
       × ((x : Homology.H (W.Concrete.actual-window left))
          (y : Homology.H (V.Concrete.actual-window right))
          → fst (LinearIso.forward T.next-page-coordinates)
              (Bilinear.value (FromSigned.homology-product pairing) x y)
            ≡ Bilinear.value (Next.products p q r u total)
                (fst (LinearIso.forward (W.next-page-coordinates left)) x)
                (fst (LinearIso.forward (V.next-page-coordinates right)) y)))

    original : Data (≤-trans (Totals.left-total p q r u) total)
      (≤-trans (Totals.right-total p q r u) total)
    original = O.pairing , O.center-value , O.homology-is-next

  lower-center : ∀ x y → Bilinear.value (SignedPairing.lower-center C.pairing) x y
    ≡ Bilinear.value (SignedPairing.lower-center O.pairing) x y
  lower-center x y = sym (λ i → Bilinear.value (SignedPairing.lower-center
    (fst (subst2-filler Data (isProp≤ _ left-total) (isProp≤ _ right-total) original i))) x y)

  center-lower : ∀ x y → Bilinear.value (SignedPairing.center-lower C.pairing) x y
    ≡ Bilinear.value (SignedPairing.center-lower O.pairing) x y
  center-lower x y = sym (λ i → Bilinear.value (SignedPairing.center-lower
    (fst (subst2-filler Data (isProp≤ _ left-total) (isProp≤ _ right-total) original i))) x y)
