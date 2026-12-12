{-# OPTIONS --safe #-}
module Hopf.CartanCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_)
import Cubical.Data.Empty as ⊥
open import Hopf.AdemPresentation using (choose₂)

-- Degree-2 classes: coefficient number d means *base-space degree* d,
-- not the RP exponent. Multiplication by U² y + y² translates the
-- degree index by 2 and 4 respectively. Arrays are zero-extended.
module Rows {ℓ} (C : ℕ → Type ℓ) (z : ∀ n → C n)
  (add : ∀ n → C n → C n → C n) (Y : ∀ n → C n → C (2 + n))
  (one : C 0) (yz : ∀ n → Y n (z n) ≡ z (2 + n))
  (lz : ∀ n (x : C n) → add n (z n) x ≡ x)
  (rz : ∀ n (x : C n) → add n x (z n) ≡ x)
  (xx : ∀ n (x : C n) → add n x x ≡ z n) where

  Array = (n : ℕ) → C n
  shift : Array → Array
  shift a zero = z 0
  shift a 1 = z 1
  shift a (suc (suc n)) = Y n (a n)

  delta : Array
  delta zero = one
  delta (suc n) = z (suc n)

  step : Array → Array
  step a n = add n (shift (shift a) n) (shift a n)

  row : ℕ → Array
  row zero = delta
  row (suc t) = step (row t)

  pow : (t : ℕ) → C (doubleℕ t)
  pow zero = one
  pow (suc t) = Y _ (pow t)

  select : ∀ n → Bool → C n → C n
  select n true x = x
  select n false x = z n

  select-add : ∀ n b c (x : C n) → add n (select n b x) (select n c x) ≡ select n (b ⊕ c) x
  select-add n true true x = xx n x
  select-add n true false x = rz n x
  select-add n false true x = lz n x
  select-add n false false x = lz n (z n)

  select-Y : ∀ n b x → Y n (select n b x) ≡ select (2 + n) b (Y n x)
  select-Y n true x = refl
  select-Y n false x = yz n

  -- The recursive second argument in (u + t) is the power t.  This
  -- auxiliary indexing makes increasing t definitionally add degree 2.
  off : ℕ → ℕ → ℕ
  off zero u = u
  off (suc t) u = suc (off t u)

  off-s : ∀ t u → off t (suc u) ≡ suc (off t u)
  off-s zero u = refl
  off-s (suc t) u = cong suc (off-s t u)

  below : ∀ t n → n < doubleℕ t → row t n ≡ z n
  below zero n p = ⊥.rec (¬-<-zero p)
  below (suc t) zero p = lz 0 (z 0)
  below (suc t) 1 p = lz 1 (z 1)
  below (suc t) (suc (suc n)) p = cong₂ (add (2 + n))
    (cong (Y n) (sparse n (pred-≤-pred (pred-≤-pred p))) ∙ yz n)
    (cong (Y n) (below t n (pred-≤-pred (pred-≤-pred p))) ∙ yz n) ∙ lz _ _
    where
    sparse : ∀ n → n < doubleℕ t → shift (row t) n ≡ z n
    sparse zero q = refl
    sparse 1 q = refl
    sparse (suc (suc n)) q = cong (Y n) (below t n (suc-< (suc-< q))) ∙ yz n

  limit : ℕ → ℕ
  limit zero = 0
  limit (suc t) = 4 + limit t

  Supported : ℕ → Array → Type _
  Supported N a = ∀ n → N < n → a n ≡ z n

  shift-bound : ∀ N a → Supported N a → Supported (2 + N) (shift a)
  shift-bound N a h zero p = refl
  shift-bound N a h 1 p = refl
  shift-bound N a h (suc (suc n)) p = cong (Y n) (h n (pred-≤-pred (pred-≤-pred p))) ∙ yz n

  row-bound : ∀ t → Supported (limit t) (row t)
  row-bound zero zero p = ⊥.rec (¬-<-zero p)
  row-bound zero (suc n) p = refl
  row-bound (suc t) n p = cong₂ (add n)
    (shift-bound _ _ (shift-bound _ _ (row-bound t)) n p)
    (shift-bound _ _ (row-bound t) n (suc-< (suc-< p))) ∙ lz n _

  sh-before : ∀ t → shift (row t) (doubleℕ (off t 0)) ≡ z _
  sh-before zero = refl
  sh-before (suc t) = cong (Y _) (below (suc t) _ bound) ∙ yz _
    where
    eq : ∀ t → off t 0 ≡ t
    eq zero = refl
    eq (suc t) = cong suc (eq t)
    bound = subst (λ v → doubleℕ v < 2 + doubleℕ t) (sym (eq t)) (≤-suc ≤-refl)

  sh-after : ∀ t u → row t (doubleℕ (off t u)) ≡ select _ (choose₂ t u) (pow (off t u))
             → shift (row t) (doubleℕ (off t (suc u))) ≡ select _ (choose₂ t u) (pow (off t (suc u)))
  sh-after t u ih = subst (λ h → shift (row t) (doubleℕ h) ≡ select _ (choose₂ t u) (pow h))
    (sym (off-s t u)) (cong (Y _) ih ∙ select-Y _ (choose₂ t u) _)

  pascal : ∀ t u → row t (doubleℕ (off t u)) ≡ select _ (choose₂ t u) (pow (off t u))
  pascal zero zero = refl
  pascal zero (suc u) = refl
  pascal (suc t) zero = cong₂ (add _)
    (cong (Y _) (sh-before t) ∙ yz _) (cong (Y _) (pascal t zero)) ∙ lz _ _
  pascal (suc t) (suc u) = cong₂ (add _)
    (cong (Y _) (sh-after t u (pascal t u)) ∙ select-Y _ (choose₂ t u) _)
    (cong (Y _) (pascal t (suc u)) ∙ select-Y _ (choose₂ t (suc u)) _)
    ∙ select-add _ (choose₂ t u) (choose₂ t (suc u)) _
