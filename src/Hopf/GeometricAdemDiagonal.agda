{-# OPTIONS --safe #-}
module Hopf.GeometricAdemDiagonal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H)
open import Hopf.GeometricAdemPolynomial
open import Hopf.GeometricAdemScalar
open import Hopf.AdemPresentation using (choose₂)

-- A test on u^p v^e after u=z, v=1+z. Multiply by (uv)^d
-- before extracting the coefficient of z^(m+k) after division by
-- (1+z)^m. This also works when the source degree m is less than d.
test : ℕ → ℕ → Bits
test m k r = kernel (m + k) r 0 m

private
  cancel : ∀ m k p e → kernel (m + k) (m + p) (m + e) m ≡ kernel k p e 0
  cancel m k p e = left m k p (m + e) m ∙ right k p m e
    where
    left : ∀ m k p e v → kernel (m + k) (m + p) e v ≡ kernel k p e v
    left zero k p e v = refl
    left (suc m) k p e v = left m k p e v
    right : ∀ k p m e → kernel k p (m + e) m ≡ kernel k p e 0
    right k zero zero e = refl
    right k zero (suc m) e = right k zero m e
    right zero (suc p) m e = refl
    right (suc k) (suc p) m e = right k p m e

  delta : ∀ k p → kernel k p 0 0 ≡ unit k p
  delta k p with discreteℕ k p
  ... | yes e = cong (λ j → kernel k j 0 0) (sym e) ∙ diag k
    where
    diag : ∀ k → kernel k k 0 0 ≡ true
    diag zero = refl
    diag (suc k) = diag k
  ... | no ne = off k p ne
    where
    off : ∀ k p → ¬ (k ≡ p) → kernel k p 0 0 ≡ false
    off zero zero n = Empty.rec (n refl)
    off zero (suc p) n = refl
    off (suc k) zero n = refl
    off (suc k) (suc p) n = off k p (λ e → n (cong suc e))

strip : ∀ m k p e → probe (test m k) (m + p) (m + e) ≡ probe (unit k) p e
strip m k p e = probe-kernel (m + k) (m + p) (m + e) m
  ∙ cancel m k p e ∙ sym (probe-kernel k p e 0) ∙ cong (λ f → probe f p e) (funExt (delta k))

-- Conversion of the two residual RP powers on i+j=d.
offsets : ∀ m d i j p q → p + i ≡ m → q + j ≡ m + i → j + i ≡ d
  → (q + d ≡ m + (i + i)) × (p + d ≡ m + j)
offsets m d i j p q a b c =
    (cong (q +_) (sym c) ∙ +-assoc q j i ∙ cong (_+ i) b ∙ sym (+-assoc m i i))
  , (cong (p +_) (sym c ∙ +-comm j i) ∙ +-assoc p i j ∙ cong (_+ j) a)

module Sum {X : Type} (D : ℕ) where
  open Rows {X} D
  marker : ∀ i d → V → ℕ → V
  marker i d y j with discreteℕ (j + i) d
  ... | yes _ = y
  ... | no _ = z

  only : ∀ i d y n → (∀ j → j ≤ n → ¬ (j + i ≡ d)) → sum n (marker i d y) ≡ z
  only i d y n out = sum-path n (λ j h → off j (out j h)) ∙ sum-zero n
    where
    off : ∀ j → ¬ (j + i ≡ d) → marker i d y j ≡ z
    off j ne with discreteℕ (j + i) d
    ... | yes e = Empty.rec (ne e)
    ... | no _ = refl

  pick : ∀ i d y n → ((∀ j → j ≤ n → ¬ (j + i ≡ d)) → y ≡ z)
    → sum n (marker i d y) ≡ y
  pick i d y zero absent with discreteℕ i d
  ... | yes _ = refl
  ... | no ne = sym (absent (λ j h e → ne (sym (cong (_+ i) (≤0→≡0 h)) ∙ e)))
  pick i d y (suc n) absent with discreteℕ (suc n + i) d
  ... | yes e = cong (_⊞ y) (only i d y n (λ j h t →
      <-irrefl (subst (_≤ n) (inj-+m {m = i} (t ∙ sym e)) h)))
    ∙ E.lUnitₕ D y
  ... | no ne = cong (_⊞ z) (pick i d y n (λ h → absent (below h))) ∙ E.rUnitₕ D y
    where
    below : (∀ j → j ≤ n → ¬ (j + i ≡ d)) → ∀ j → j ≤ suc n → ¬ (j + i ≡ d)
    below h j le t with ≤-split le
    ... | inl low = h j (pred-≤-pred low) t
    ... | inr e = ne (sym (cong (_+ i) e) ∙ t)

  trim : ∀ h k (t : ℕ → V) → (∀ i → k < i → t i ≡ z) → sum (h + k) t ≡ sum k t
  trim zero k t van = refl
  trim (suc h) k t van = cong₂ _⊞_ (trim h k t van) (van (suc (h + k)) (suc-≤-suc (h , refl)))
    ∙ E.rUnitₕ D (sum k t)

  change : ∀ m d t → (∀ i → m < i → t i ≡ z) → (∀ i → d < i → t i ≡ z) → sum m t ≡ sum d t
  change m d t a b = sym (trim d m t a) ∙ cong (λ k → sum k t) (+-comm d m) ∙ trim m d t b
