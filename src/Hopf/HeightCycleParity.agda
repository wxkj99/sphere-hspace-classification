{-# OPTIONS --safe #-}
module Hopf.HeightCycleParity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; predℕ; doubleℕ; +-zero; +-suc; +-comm; +-assoc; injSuc; snotz)
open import Cubical.Data.Nat.Order hiding (lt; eq)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; notnot; ⊕-comm)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
open import Hopf.DegreeLemmas using (double-as-sum)

private
  cancel : ∀ a b c → (a ⊕ b) ⊕ (b ⊕ c) ≡ a ⊕ c
  cancel false false c = refl
  cancel false true c = notnot c
  cancel true false c = refl
  cancel true true c = refl

  double-step : ∀ n r → choose₂ (suc (suc n)) (suc (suc r)) ≡ choose₂ n r ⊕ choose₂ n (suc (suc r))
  double-step n r = cancel (choose₂ n r) (choose₂ n (suc r)) (choose₂ n (suc (suc r)))

  even-odd : ∀ n r → choose₂ (doubleℕ n) (suc (doubleℕ r)) ≡ false
  even-odd zero r = refl
  even-odd (suc n) zero = notnot (choose₂ (doubleℕ n) 1) ∙ even-odd n 0
  even-odd (suc n) (suc r) = double-step (doubleℕ n) (suc (doubleℕ r))
    ∙ cong₂ _⊕_ (even-odd n r) (even-odd n (suc r))

  odd-even : ∀ n r → choose₂ (suc (doubleℕ n)) (doubleℕ r) ≡ choose₂ n r
  odd-even zero zero = refl
  odd-even zero (suc r) = refl
  odd-even (suc n) zero = refl
  odd-even (suc n) (suc r) = double-step (suc (doubleℕ n)) (doubleℕ r)
    ∙ cong₂ _⊕_ (odd-even n r) (odd-even n (suc r))

  even≢odd : ∀ a b → doubleℕ a ≡ suc (doubleℕ b) → Empty.⊥
  even≢odd zero b p = snotz (sym p)
  even≢odd (suc a) zero p = snotz (injSuc p)
  even≢odd (suc a) (suc b) p = even≢odd a b (injSuc (injSuc p))

  dadd : ∀ a b → doubleℕ a + doubleℕ b ≡ doubleℕ (a + b)
  dadd zero b = refl
  dadd (suc a) b = cong (2 +_) (dadd a b)

  dinj : ∀ a b → doubleℕ a ≡ doubleℕ b → a ≡ b
  dinj zero zero p = refl
  dinj zero (suc b) p = Empty.rec (snotz (sym p))
  dinj (suc a) zero p = Empty.rec (snotz p)
  dinj (suc a) (suc b) p = cong suc (dinj a b (injSuc (injSuc p)))

  mask : ℕ → ℕ
  mask zero = 0
  mask (suc j) = suc (doubleℕ (mask j))

  mask-power : ∀ j → suc (mask j) ≡ pow2 j
  mask-power zero = refl
  mask-power (suc j) = double-as-sum (suc (mask j)) ∙ cong₂ _+_ (mask-power j) (mask-power j)

  parity : ∀ n → Σ[ k ∈ ℕ ] ((n ≡ doubleℕ k) ⊎ (n ≡ suc (doubleℕ k)))
  parity zero = 0 , inl refl
  parity (suc n) with parity n
  ... | k , inl p = k , inr (cong suc p)
  ... | k , inr p = suc k , inl (cong suc p)

  complementary : ∀ j n u → n + u ≡ mask j → 0 < u → choose₂ n u ≡ false
  complementary zero n u path pos = Empty.rec (¬-<-zero (subst (0 <_) path (<≤-trans pos ≤SumRight)))
  complementary (suc j) n u path pos with parity n | parity u
  ... | a , inl p | b , inl q = Empty.rec (even≢odd (a + b) (mask j) (sym (dadd a b) ∙ sym (cong₂ _+_ p q) ∙ path))
  ... | a , inl p | b , inr q = cong₂ choose₂ p q ∙ even-odd a b
  ... | a , inr p | b , inr q = Empty.rec (even≢odd (suc (a + b)) (mask j)
    (cong suc (sym (cong suc (dadd a b)) ∙ sym (+-suc (doubleℕ a) (doubleℕ b)))
      ∙ sym (cong₂ _+_ p q) ∙ path))
  ... | a , inr p | zero , inl q = Empty.rec (¬-<-zero (subst (0 <_) q pos))
  ... | a , inr p | suc b , inl q = cong₂ choose₂ p q ∙ odd-even a (suc b)
    ∙ complementary j a (suc b) (dinj (a + suc b) (mask j) (sym (dadd a (suc b)) ∙ injSuc (sym (cong₂ _+_ p q) ∙ path))) zero-<suc

-- The lower j binary digits of n are the complement of those of u.
-- A positive column cannot be contained in its complement.
complement-zero : ∀ j n u → suc (n + u) ≡ pow2 j → 0 < u → choose₂ n u ≡ false
complement-zero j n u path pos = complementary j n u (injSuc (path ∙ sym (mask-power j))) pos


private
  above : ∀ n u → n < u → choose₂ n u ≡ false
  above n zero bad = Empty.rec (¬-<-zero bad)
  above zero (suc u) _ = refl
  above (suc n) (suc u) lt = cong₂ _⊕_ (above n u (pred-≤-pred lt)) (above n (suc u) (suc-< lt))

  diagonal : ∀ n → choose₂ n n ≡ true
  diagonal zero = refl
  diagonal (suc n) = cong₂ _⊕_ (diagonal n) (above n (suc n) ≤-refl)

choose-sym : ∀ a b → choose₂ (a + b) a ≡ choose₂ (a + b) b
choose-sym zero b = sym (diagonal b)
choose-sym (suc a) zero = cong (λ n → choose₂ n (suc a)) (+-zero (suc a)) ∙ diagonal (suc a)
choose-sym (suc a) (suc b) = subst (λ n → choose₂ n (suc a) ≡ choose₂ n (suc b))
  (sym (cong suc (+-suc a b))) (cong₂ _⊕_ left (choose-sym (suc a) b) ∙ ⊕-comm (choose₂ (suc (a + b)) (suc b)) (choose₂ (suc (a + b)) b))
  where
  left : choose₂ (suc (a + b)) a ≡ choose₂ (suc (a + b)) (suc b)
  left = subst (λ n → choose₂ n a ≡ choose₂ n (suc b)) (+-suc a b) (choose-sym a (suc b))

-- This is the coefficient of a positive index in Sq^(h-1) Sq^h.
adem-interior : ∀ j a u → suc a ≡ pow2 j → u + u ≤ a → 0 < u
  → choose₂ (pow2 j ∸ suc u) (a ∸ (u + u)) ≡ false
adem-interior j a u p le pos = cong (λ n → choose₂ n r) degree
  ∙ choose-sym r u ∙ complement-zero j (r + u) u (cong suc (sym (+-assoc r u u) ∙ remainder) ∙ p) pos
  where
  r = a ∸ (u + u)
  remainder : r + (u + u) ≡ a
  remainder = ≤-∸-+-cancel le
  degree : pow2 j ∸ suc u ≡ r + u
  degree = cong (_∸ suc u) (sym p)
    ∙ cong (_∸ u) (sym remainder)
    ∙ cong (_∸ u) (+-assoc r u u)
    ∙ Cubical.Data.Nat.+∸ (r + u) u

-- Public low-bit facts used by the height-doubling Adem calculation.
choose-even-odd : ∀ n r → choose₂ (doubleℕ n) (suc (doubleℕ r)) ≡ false
choose-even-odd = even-odd

choose-odd-even : ∀ n r → choose₂ (suc (doubleℕ n)) (doubleℕ r) ≡ choose₂ n r
choose-odd-even = odd-even

double-injective : ∀ a b → doubleℕ a ≡ doubleℕ b → a ≡ b
double-injective = dinj

double-not-odd : ∀ a b → doubleℕ a ≡ suc (doubleℕ b) → Empty.⊥
double-not-odd = even≢odd

split-parity : ∀ n → Σ[ k ∈ ℕ ] ((n ≡ doubleℕ k) ⊎ (n ≡ suc (doubleℕ k)))
split-parity = parity
