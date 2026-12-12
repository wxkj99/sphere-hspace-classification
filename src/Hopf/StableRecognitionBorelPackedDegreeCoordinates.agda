{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelPackedDegreeCoordinates where

-- Equality of packed graded values gives equality in any common
-- displayed bidegree.  Nat-index proof uniqueness is used explicitly;
-- no equality or discreteness of the graded value type is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Sigma using (_×_)

module At {ℓ : Level} (A : ℕ → ℕ → Type ℓ) where
  Pack : Type ℓ
  Pack = Σ (ℕ × ℕ) (λ degree → A (fst degree) (snd degree))

  coordinate : (z : Pack) {p q : ℕ} → fst (fst z) ≡ p → snd (fst z) ≡ q → A p q
  coordinate z a b = subst2 A a b (snd z)

  agree : {z w : Pack} → z ≡ w → {p q : ℕ}
    (zp : fst (fst z) ≡ p) (zq : snd (fst z) ≡ q)
    (wp : fst (fst w) ≡ p) (wq : snd (fst w) ≡ q)
    → coordinate z zp zq ≡ coordinate w wp wq
  agree {z} same {p} {q} zp zq wp wq = J
    (λ w same → (wp : fst (fst w) ≡ p) (wq : snd (fst w) ≡ q)
      → coordinate z zp zq ≡ coordinate w wp wq)
    (λ wp wq → cong₂ (λ (a : fst (fst z) ≡ p) (b : snd (fst z) ≡ q) → coordinate z a b)
      (isSetℕ _ _ zp wp) (isSetℕ _ _ zq wq)) same wp wq
