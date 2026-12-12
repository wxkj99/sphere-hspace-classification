{-# OPTIONS --safe #-}
module Hopf.DetectorParity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-comm)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (true; false; _⊕_)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.BinaryAdem using (all-ones)
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)

-- In row h = 2^k the two entries above each inner position are both 1.
power-interior : (k u : ℕ) → 0 < u → u < pow2 k → choose₂ (pow2 k) u ≡ false
power-interior k zero positive _ = Empty.rec (¬-<-zero positive)
power-interior k (suc u) _ below =
  cong (λ n → choose₂ n (suc u)) (sym (positive-pred (pow2 k) (pow2-positive k)))
  ∙ cong₂ _⊕_ (all-ones k u (suc-< below)) (all-ones k (suc u) below)

private
  -- Below column h, row h+b is indistinguishable from row b: start
  -- at the interior vanishing above, then propagate it by Pascal.
  low-columns : (b k u : ℕ) → u < pow2 k → choose₂ (b + pow2 k) u ≡ choose₂ b u
  low-columns b k zero _ = refl
  low-columns zero k (suc u) below = power-interior k (suc u) zero-<suc below
  low-columns (suc b) k (suc u) below =
    cong₂ _⊕_ (low-columns b k u (suc-< below)) (low-columns b k (suc u) below)

  above : (n u : ℕ) → n < u → choose₂ n u ≡ false
  above n zero impossible = Empty.rec (¬-<-zero impossible)
  above zero (suc u) _ = refl
  above (suc n) (suc u) p = cong₂ _⊕_ (above n u (pred-≤-pred p)) (above n (suc u) (suc-< p))

  end : (n : ℕ) → choose₂ n n ≡ true
  end zero = refl
  end (suc n) = cong₂ _⊕_ (end n) (above n (suc n) ≤-refl)

  half<whole : (a : ℕ) → pow2 a < pow2 (suc a)
  half<whole a = ≤-+-≤ (pow2-positive a) ≤-refl

-- Parameter a = k−1 ensures k ≥ 1. This row determines Sq^h on
-- y^(3h/2), h = 2^(a+1); u is half the square's cohomological degree.
detectorExponent : ℕ → ℕ
detectorExponent a = pow2 (suc a) + pow2 a

detector-lower : (a u : ℕ) → 0 < u → u < pow2 a → choose₂ (detectorExponent a) u ≡ false
detector-lower a u positive below = cong (λ n → choose₂ n u) (+-comm (pow2 (suc a)) (pow2 a))
  ∙ low-columns (pow2 a) (suc a) u (<-trans below (half<whole a))
  ∙ power-interior a u positive below

detector-critical : (a : ℕ) → choose₂ (detectorExponent a) (pow2 a) ≡ true
detector-critical a = cong (λ n → choose₂ n (pow2 a)) (+-comm (pow2 (suc a)) (pow2 a))
  ∙ low-columns (pow2 a) (suc a) (pow2 a) (half<whole a) ∙ end (pow2 a)

-- Public finite-row identities used by the critical height polynomial
-- calculation; these are the same proved Pascal recursions above.
power-low-columns : (b k u : ℕ) → u < pow2 k
  → choose₂ (b + pow2 k) u ≡ choose₂ b u
power-low-columns = low-columns

choose-diagonal : (n : ℕ) → choose₂ n n ≡ true
choose-diagonal = end
