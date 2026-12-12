{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPageProducts where

-- Genuine recursion on the page number.  There are no geometric,
-- Leibniz, kernel or cross-length inputs: all are the actual theorems.
-- Native stages >=3 are sufficient for every selected finite window.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionSignedWindowPairing using (module FromSigned)
import Hopf.StableRecognitionDerivedPositiveCoordinates as Positive
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionDerivedPageProductFamily as Family
import Hopf.StableRecognitionDerivedPageProductStep as Step
import Hopf.StableRecognitionDerivedPageWindowPairing as Window

module Sections (B : Type) (F : B → Type) (M N : ℕ) where
  all-pages : (s : ℕ) → Family.Sections.Family B F M N s
  all-pages zero a b k l left-large right-large = Initial.At.result B F M N a b k l
    (Positive.predecessor a left-large) (Positive.predecessor b right-large)
    (Positive.successor a left-large) (Positive.successor b right-large)
  all-pages (suc s) = Step.At.result B F M N s (all-pages s)

  module At (s a b k l : ℕ) (left-large : 3 ≤ a) (right-large : 3 ≤ b) where
    product = ProductData.short-product (all-pages s a b k l left-large right-large)
    on-long = ProductData.restrict-product (all-pages s a b k l left-large right-large)

  module Native (s a b k l : ℕ) (left-large : 3 ≤ a) (right-large : 3 ≤ b) where
    private
      module W = Window.At B F M N s (all-pages s) a b k l left-large right-large
      module Nxt = Step.At B F M N s (all-pages s) a b k l left-large right-large

    pairing = W.pairing
    products = W.products
    representatives = W.representatives
    kernels = W.kernels
    target-coordinate = Nxt.target-coordinate

    homology-is-next : ∀ x y
      → Bilinear.value (FromSigned.homology-product pairing) x y
        ≡ fst (LinearIso.forward target-coordinate)
          (Bilinear.value (At.product (suc s) a b k l left-large right-large) x y)
    homology-is-next = Nxt.homology-is-next
