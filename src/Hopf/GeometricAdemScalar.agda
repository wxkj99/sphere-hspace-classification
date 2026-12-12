{-# OPTIONS --safe #-}
module Hopf.GeometricAdemScalar where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation using (choose₂)

xorComm : ∀ x y → x ⊕ y ≡ y ⊕ x
xorComm false false = refl
xorComm false true = refl
xorComm true false = refl
xorComm true true = refl

self : ∀ x → x ⊕ x ≡ false
self false = refl
self true = refl

private
  cancel : ∀ x y → x ⊕ (x ⊕ y) ≡ y
  cancel false y = refl
  cancel true false = refl
  cancel true true = refl

  above : ∀ n k → n < k → choose₂ n k ≡ false
  above n zero h = Empty.rec (¬-<-zero h)
  above zero (suc k) h = refl
  above (suc n) (suc k) h = cong₂ _⊕_ (above n k (pred-≤-pred h)) (above n (suc k) (suc-< h))

  diag : ∀ n → choose₂ n n ≡ true
  diag zero = refl
  diag (suc n) = cong₂ _⊕_ (diag n) (above n (suc n) ≤-refl)

  mirror : ∀ k h → choose₂ (k + h) k ≡ choose₂ (k + h) h
  mirror zero h = sym (diag h)
  mirror (suc k) zero = cong (λ n → choose₂ (suc n) (suc k)) (+-zero k) ∙ diag (suc k)
  mirror (suc k) (suc h) = cong₂ _⊕_ (mirror k (suc h))
    (cong (λ n → choose₂ n (suc k)) (+-suc k h) ∙ mirror (suc k) h
     ∙ cong (λ n → choose₂ n h) (sym (+-suc k h))) ∙ xorComm (choose₂ (k + suc h) (suc h)) (choose₂ (k + suc h) h)

-- The central coefficient vanishes mod two in every positive even row.
central : ∀ k → choose₂ (suc k + suc k) (suc k) ≡ false
central k = cong₂ _⊕_ (mirror k (suc k)) refl ∙ self (choose₂ (k + suc k) (suc k))

-- [z^k](1+z)^(n-v). Store the signed exponent as a pair, so no
-- Laurent series or unverified convention for negative coefficients is used.
B : ℕ → ℕ → ℕ → Bool
B n zero k = choose₂ n k
B zero (suc v) k = choose₂ (k + v) k
B (suc n) (suc v) k = B n v k

B0 : ∀ n v → B n v 0 ≡ true
B0 n zero = refl
B0 zero (suc v) = refl
B0 (suc n) (suc v) = B0 n v

pascal : ∀ n v k → B (suc n) v (suc k) ≡ B n v k ⊕ B n v (suc k)
pascal n zero k = refl
pascal (suc n) (suc v) k = pascal n v k
pascal zero (suc zero) k = above 0 (suc k) (suc-≤-suc zero-≤) ∙ sym
  (cong₂ _⊕_ (cong (λ n → choose₂ n k) (+-zero k) ∙ diag k)
             (cong (λ n → choose₂ n (suc k)) (+-zero (suc k)) ∙ diag (suc k)))
pascal zero (suc (suc v)) k = cong (λ n → choose₂ n (suc k)) (sym (+-suc k v))
  ∙ sym (cancel (choose₂ (k + suc v) k) (choose₂ (k + suc v) (suc k)))

-- Upper-index reflection, valid even when n-v is nonnegative: in that
-- case both coefficients are above the diagonal. No positivity of a-b.
reflectB : ∀ n v k h → n + suc h ≡ v + k → B n v k ≡ choose₂ h k
reflectB n zero k h e = above n k (h , +-comm h (suc n) ∙ sym (+-suc n h) ∙ e)
                        ∙ sym (above h k (n , e))
reflectB zero (suc v) k h e = cong (λ j → choose₂ j k) (+-comm k v ∙ sym (injSuc e))
reflectB (suc n) (suc v) k h e = reflectB n v k h (injSuc e)

positiveB : ∀ n v h → n ≡ h + v → ∀ k → B n v k ≡ choose₂ h k
positiveB n zero h e k = cong (λ j → choose₂ j k) (e ∙ +-zero h)
positiveB zero (suc v) h e k = Empty.rec (snotz (sym (e ∙ +-suc h v)))
positiveB (suc n) (suc v) h e = positiveB n v h (injSuc (e ∙ +-suc h v))

-- A linear test on polynomials is determined by its values f(p) on z^p.
-- probe f p e tests z^p(1+z)^e by expanding one factor at a time.
probe : (ℕ → Bool) → ℕ → ℕ → Bool
probe f p zero = f p
probe f p (suc e) = probe f p e ⊕ probe f (suc p) e

-- Coefficient of z^a in z^p(1+z)^(e-v), zero if the shift overshoots.
kernel : (a p e v : ℕ) → Bool
kernel a zero e v = B e v a
kernel zero (suc p) e v = false
kernel (suc a) (suc p) e v = kernel a p e v

private
  kstep : ∀ a p e v → kernel a p (suc e) v ≡ kernel a p e v ⊕ kernel a (suc p) e v
  kstep zero (suc p) e v = refl
  kstep (suc a) (suc p) e v = kstep a p e v
  kstep zero zero e v = B0 (suc e) v ∙ sym (cong (_⊕ false) (B0 e v))
  kstep (suc a) zero e v = pascal e v a ∙ xorComm (B e v a) (B e v (suc a))

probe-kernel : ∀ a p e v → probe (λ j → kernel a j 0 v) p e ≡ kernel a p e v
probe-kernel a p zero v = refl
probe-kernel a p (suc e) v = cong₂ _⊕_ (probe-kernel a p e v) (probe-kernel a (suc p) e v)
  ∙ sym (kstep a p e v)

kernel-in : ∀ a p e v → p ≤ a → kernel a p e v ≡ B e v (a ∸ p)
kernel-in zero zero e v _ = refl
kernel-in (suc a) zero e v _ = refl
kernel-in zero (suc p) e v h = Empty.rec (¬-<-zero h)
kernel-in (suc a) (suc p) e v h = kernel-in a p e v (pred-≤-pred h)

kernel-out : ∀ a p e v → a < p → kernel a p e v ≡ false
kernel-out a zero e v h = Empty.rec (¬-<-zero h)
kernel-out zero (suc p) e v h = refl
kernel-out (suc a) (suc p) e v h = kernel-out a p e v (pred-≤-pred h)
