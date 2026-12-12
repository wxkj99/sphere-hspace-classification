{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemParameters where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ)
open import LW.CohBase
open import LW.CohKunneth using (coefficient)
open PlusBis

-- These are types of the three pending inputs, not postulates.
-- The degree-one instance of Sq^0 suffices for the Bullett--Macdonald expansion.
Vanishing : (ℓ : Level) → Type (ℓ-suc ℓ)
Vanishing ℓ = (n d : ℕ) (p : d ≤ n +' n) → d < n
  → {W : Type ℓ} (y : H n W)
  → coefficient (n +' n) d p (T n y) ≡ 0ₕ d

ZeroOne : (ℓ : Level) → Type (ℓ-suc ℓ)
ZeroOne ℓ = {W : Type ℓ} (y : H 1 W) → SqH 1 0 (1 , refl) y ≡ y

Additive : (ℓ : Level) → Type (ℓ-suc ℓ)
Additive ℓ = (n i : ℕ) (p : i ≤ n) {W : Type ℓ} (y z : H n W)
  → SqH n i p (y +[ n ]ₕ z)
    ≡ (SqH n i p y +[ i +' n ]ₕ SqH n i p z)
