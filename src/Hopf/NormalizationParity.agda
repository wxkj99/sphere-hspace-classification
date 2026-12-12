{-# OPTIONS --safe #-}
module Hopf.NormalizationParity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-assoc; +-comm; ∸+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (true; false; _⊕_)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.BinaryAdem using (all-ones)
open import Hopf.DetectorParity using (power-interior)
open import Hopf.Dimensions using (pow2; pow2-positive)

private
  above : (n u : ℕ) → n < u → choose₂ n u ≡ false
  above n zero p = Empty.rec (¬-<-zero p)
  above zero (suc u) p = refl
  above (suc n) (suc u) p = cong₂ _⊕_ (above n u (pred-≤-pred p)) (above n (suc u) (suc-< p))

  diagonal : (n : ℕ) → choose₂ n n ≡ true
  diagonal zero = refl
  diagonal (suc n) = cong₂ _⊕_ (diagonal n) (above n (suc n) ≤-refl)

pred-diagonal : (b : ℕ) → 0 < b → choose₂ (predℕ b) b ≡ false
pred-diagonal zero p = Empty.rec (¬-<-zero p)
pred-diagonal (suc b) _ = above b (suc b) ≤-refl

power-clearance : (j a : ℕ) → a < pow2 j → choose₂ (predℕ (pow2 j)) a ≡ true
power-clearance = all-ones

record Normalization (a b : ℕ) : Type where
  private c = b ∸ a
  field
    double-positive : 0 < a + a
    double-below    : a + a < c + c
    gap-positive    : 0 < c
    gap-below       : c < b
    total-degree    : (a + a) + c ≡ a + b
    gap-coefficient : choose₂ (predℕ c) (a + a) ≡ true

private
  Interior : ℕ → Type
  Interior h = (u : ℕ) → 0 < u → u < h → choose₂ h u ≡ false

  -- Pascal propagates the zeros of row h: the first h columns repeat
  -- after shifting by h, and column h stays one in rows h through 2h−1.
  low : (h : ℕ) → Interior h → (t u : ℕ) → u < h → choose₂ (t + h) u ≡ choose₂ t u
  low h van t zero p = refl
  low h van zero (suc u) p = van (suc u) zero-<suc p
  low h van (suc t) (suc u) p = cong₂ _⊕_ (low h van t u (suc-< p)) (low h van t (suc u) p)

  edge : (h : ℕ) → Interior h → (t : ℕ) → t < h → choose₂ (t + h) h ≡ true
  edge h van zero p = diagonal h
  edge zero van (suc t) p = Empty.rec (¬-<-zero p)
  edge (suc h) van (suc t) p = cong₂ _⊕_
    (low (suc h) van t h ≤-refl ∙ above t h (pred-≤-pred p))
    (edge (suc h) van t (suc-< p))

  pred-plus : (c b : ℕ) → 0 < c → predℕ (c + b) ≡ predℕ c + b
  pred-plus zero b p = Empty.rec (¬-<-zero p)
  pred-plus (suc c) b p = refl

  record Gap (a b c : ℕ) : Type where
    constructor gap
    field
      join : a + c ≡ b
      room : a < c
      odd  : choose₂ (predℕ c) (a + a) ≡ true

  module Build (i : ℕ) where
    private
      a = pow2 i
      h = pow2 (suc i)
      a<h : a < h
      a<h = ≤-+-≤ (pow2-positive i) ≤-refl

    -- At b=4a the row is (a−1)+2a. Doubling b adds b to the row,
    -- which does not change column 2a since 2a < b.
    start : Gap a (h + h) (a + h)
    start = gap (+-assoc a a h) (≤<-trans ≤SumRight (<-+ˡ {k = a} a<h))
      (cong (λ n → choose₂ n h) (pred-plus a h (pow2-positive i))
        ∙ edge h (power-interior (suc i)) (predℕ a) (≤<-trans ≤-predℕ a<h))

    step : (j c : ℕ) → Gap a (pow2 j) c → Gap a (pow2 (suc j)) (c + pow2 j)
    step j c (gap join room odd) = gap
      (+-assoc a c b ∙ cong (_+ b) join)
      (<≤-trans room ≤SumLeft)
      (cong (λ n → choose₂ n h) (pred-plus c b (<-trans (pow2-positive i) room))
        ∙ low b (power-interior j) (predℕ c) h (subst (h <_) join (<-+ˡ room)) ∙ odd)
      where b = pow2 j

    build : (d : ℕ) → Σ ℕ (Gap a (pow2 (d + suc (suc i))))
    build zero = (a + h) , start
    build (suc d) with build d
    ... | c , g = (c + pow2 (d + suc (suc i))) , step (d + suc (suc i)) c g

normalization : (i j : ℕ) → suc (suc i) ≤ j → Normalization (pow2 i) (pow2 j)
normalization i j (d , endpoint) with subst (λ k → Σ ℕ (Gap (pow2 i) (pow2 k))) endpoint (Build.build i d)
... | c , g = finish (subst (Gap a b) (sym (cong (_∸ a) (sym (Gap.join g)) ∙ ∸+ c a)) g)
  where
  a = pow2 i
  b = pow2 j
  finish : Gap a b (b ∸ a) → Normalization a b
  finish (gap join room odd) = record
    { double-positive = pow2-positive (suc i)
    ; double-below = <-+-< room room
    ; gap-positive = <-trans (pow2-positive i) room
    ; gap-below = subst ((b ∸ a) <_) join (<-+ʳ (pow2-positive i))
    ; total-degree = sym (+-assoc a a (b ∸ a)) ∙ cong (a +_) join
    ; gap-coefficient = odd }
