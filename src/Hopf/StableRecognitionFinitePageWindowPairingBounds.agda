{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFinitePageWindowPairingBounds where

-- The signed pairing and BOTH its current and next formulas move as
-- one dependent package when total-bound witnesses are changed.  In
-- particular (0,0) may use zero<= and the right/target bounds may be
-- literally the same witness required by the retained unit proof.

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
import Hopf.StableRecognitionFinitePageProductCoordinates as Bounds
import Hopf.StableRecognitionFinitePageWindowPairing as Original

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : suc s ≤ guard D)
  (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D)
  (left-total : p + q ≤ guard D) (right-total : r + u ≤ guard D) where
  private
    module P = Finite.At B F D
    module Current = Products.At B F D s (<-weaken pages)
    module Next = Products.At B F D (suc s) pages
    module T = P.Step s (p + r) (q + u) pages total
    module O = Original.At B F D s pages p q r u total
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

    original : Data (≤-trans (Bounds.left-total p q r u) total)
      (≤-trans (Bounds.right-total p q r u) total)
    original = O.pairing , O.center-value , O.homology-is-next

    chosen : Data left-total right-total
    chosen = subst2 Data (isProp≤ _ left-total) (isProp≤ _ right-total) original

  pairing : SignedPairing (W.Concrete.actual-window left-total)
    (V.Concrete.actual-window right-total) T.Concrete.actual-window
  pairing = fst chosen

  center-value : ∀ x y → Bilinear.value (SignedPairing.center-center pairing) x y
    ≡ Bilinear.value (Current.products p q r u total) x y
  center-value = fst (snd chosen)

  homology-is-next : (x : Homology.H (W.Concrete.actual-window left-total))
    (y : Homology.H (V.Concrete.actual-window right-total))
    → fst (LinearIso.forward T.next-page-coordinates)
        (Bilinear.value (FromSigned.homology-product pairing) x y)
      ≡ Bilinear.value (Next.products p q r u total)
        (fst (LinearIso.forward (W.next-page-coordinates left-total)) x)
        (fst (LinearIso.forward (V.next-page-coordinates right-total)) y)
  homology-is-next = snd (snd chosen)
