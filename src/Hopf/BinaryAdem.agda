{-# OPTIONS --safe #-}
module Hopf.BinaryAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-suc; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; true; false; not; _⊕_)
open import Cubical.Data.Bool.Properties using (notnot)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.Dimensions using (pow2; Power; pow2-positive)

private
  half : ℕ → ℕ
  half zero = 0
  half (suc zero) = 0
  half (suc (suc n)) = suc (half n)

  cancel-middle : (a b c : Bool) → (a ⊕ b) ⊕ (b ⊕ c) ≡ a ⊕ c
  cancel-middle false false c = refl
  cancel-middle false true c = notnot c
  cancel-middle true false c = refl
  cancel-middle true true c = refl

  -- Applying Pascal twice leaves only the two outside coefficients in F₂.
  double-step : (n r : ℕ) → choose₂ (suc (suc n)) (suc (suc r))
                            ≡ choose₂ n r ⊕ choose₂ n (suc (suc r))
  double-step n r = cancel-middle (choose₂ n r) (choose₂ n (suc r)) (choose₂ n (suc (suc r)))

  -- Least binary digit of 2n+1 is one: either parity of the column
  -- has exactly the same coefficient after halving the row and column.
  odd-row : (n r : ℕ) → choose₂ (suc (doubleℕ n)) r ≡ choose₂ n (half r)
  odd-row zero zero = refl
  odd-row zero (suc zero) = refl
  odd-row zero (suc (suc r)) = refl
  odd-row (suc n) zero = refl
  odd-row (suc n) (suc zero) = notnot (choose₂ (suc (doubleℕ n)) 1) ∙ odd-row n 1
  odd-row (suc n) (suc (suc r)) = double-step (suc (doubleℕ n)) r ∙ cong₂ _⊕_ (odd-row n r) (odd-row n (suc (suc r)))

  mask : ℕ → ℕ
  mask zero = zero
  mask (suc a) = suc (doubleℕ (mask a))

  twice : ∀ n → doubleℕ n ≡ n + n
  twice zero = refl
  twice (suc n) = cong (λ t → suc (suc t)) (twice n) ∙ cong suc (sym (+-suc n n))

  mask-suc : ∀ a → suc (mask a) ≡ pow2 a
  mask-suc zero = refl
  mask-suc (suc a) = twice (suc (mask a)) ∙ cong₂ _+_ (mask-suc a) (mask-suc a)

  half-bound : (n r : ℕ) → r ≤ suc (doubleℕ n) → half r ≤ n
  half-bound n zero p = zero-≤
  half-bound n (suc zero) p = zero-≤
  half-bound zero (suc (suc r)) p = Empty.rec (¬-<-zero (pred-≤-pred p))
  half-bound (suc n) (suc (suc r)) p = suc-≤-suc (half-bound n r (pred-≤-pred (pred-≤-pred p)))

  full-row : (a r : ℕ) → r ≤ mask a → choose₂ (mask a) r ≡ true
  full-row zero zero _ = refl
  full-row zero (suc r) p = Empty.rec (¬-<-zero p)
  full-row (suc a) r p = odd-row (mask a) r ∙ full-row a (half r) (half-bound (mask a) r p)

all-ones : (a r : ℕ) → r < pow2 a → choose₂ (predℕ (pow2 a)) r ≡ true
all-ones a r p = cong (λ n → choose₂ n r) (sym (cong predℕ (mask-suc a)))
                ∙ full-row a r (pred-≤-pred (subst (suc r ≤_) (sym (mask-suc a)) p))

private
  -- Increment the low bits; when they overflow, carry to the exponent.
  bracket : (n : ℕ) → Σ[ a ∈ ℕ ] Σ[ r ∈ ℕ ] ((r < pow2 a) × (r + pow2 a ≡ suc n))
  bracket zero = 0 , 0 , ≤-refl , refl
  bracket (suc n) with bracket n
  ... | a , r , p , path with ≤-split p
  ... | inl smaller = a , suc r , smaller , cong suc path
  ... | inr carry = suc a , 0 , pow2-positive (suc a) , (cong (_+ pow2 a) (sym carry) ∙ cong suc path)

split-nonpower : (d : ℕ) → 2 ≤ d → ¬ Power d
  → Σ[ a ∈ ℕ ] Σ[ r ∈ ℕ ] ((0 < r) × (r < pow2 a) × (r + pow2 a ≡ d) × (choose₂ (predℕ (pow2 a)) r ≡ true))
split-nonpower zero lo _ = Empty.rec (¬-<-zero lo)
split-nonpower (suc n) lo np with bracket n
... | a , zero , p , path = Empty.rec (np (a , sym path))
... | a , suc r , p , path = a , suc r , zero-<suc , p , path , all-ones a (suc r) p
