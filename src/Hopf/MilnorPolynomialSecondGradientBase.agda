{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondGradientBase where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; ≤Dec)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorZetaProfileSums as Sums
open import Hopf.MilnorProfileResidues using (label; label-proof)

module At (N m : ℕ) where
  open Polynomial.At N
  module B = Blocks.At N
  module Sum = Sums.At ring

  private
    choose : (i : Fin N) → Dec (toℕ i ≤ m) → P → P
    choose i (yes active) p = B.include m (label m i active) p
    choose i (no high) p = z

  component : Fin N → P → P
  component i = choose i (≤Dec (toℕ i) m)

  gradient : (Fin N → P) → P
  gradient f = Sum.sum N (λ i → component i (f i))

  opaque
    active : (i : Fin N) (low : toℕ i ≤ m) (p : P)
      → component i p ≡ B.include m (label m i low) p
    active i low p = finish (≤Dec (toℕ i) m)
      where
      finish : (decision : Dec (toℕ i ≤ m))
        → choose i decision p ≡ B.include m (label m i low) p
      finish (yes small) = cong (λ s → B.include m s p) (label-proof m i small low)
      finish (no high) = Empty.rec (high low)

    inactive : (i : Fin N) → ¬ (toℕ i ≤ m) → ∀ p → component i p ≡ z
    inactive i high p = finish (≤Dec (toℕ i) m)
      where
      finish : (decision : Dec (toℕ i ≤ m)) → choose i decision p ≡ z
      finish (yes small) = Empty.rec (high small)
      finish (no large) = refl

    zero-component : ∀ i → component i z ≡ z
    zero-component i = finish (≤Dec (toℕ i) m)
      where
      finish : (decision : Dec (toℕ i ≤ m)) → choose i decision z ≡ z
      finish (yes low) = refl
      finish (no high) = refl

    add-component : ∀ i p q → component i (p ⊞ q) ≡ component i p ⊞ component i q
    add-component i p q = finish (≤Dec (toℕ i) m)
      where
      finish : (decision : Dec (toℕ i ≤ m))
        → choose i decision (p ⊞ q) ≡ choose i decision p ⊞ choose i decision q
      finish (yes low) = refl
      finish (no high) = sym (add-unit z)
