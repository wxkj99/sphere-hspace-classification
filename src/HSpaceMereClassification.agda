{-# OPTIONS --safe --cubical --guardedness #-}
module HSpaceMereClassification where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Nat using (ℕ; isSetℕ; znots; injSuc)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.HITs.PropositionalTruncation using (∥_∥₁; ∣_∣₁; squash₁)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)

HSpaceExists : ℕ → Type
HSpaceExists n = ∥ HSpace (S₊∙ n) ∥₁

AllowedDimension : ℕ → Type
AllowedDimension n = (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))

allowed-dimension-is-prop : (n : ℕ) → isProp (AllowedDimension n)
allowed-dimension-is-prop n = isProp⊎ (isSetℕ n 0)
  (isProp⊎ (isSetℕ n 1)
    (isProp⊎ (isSetℕ n 3) (isSetℕ n 7)
      (apart λ q → znots (injSuc (injSuc (injSuc q)))))
    (λ p → Sum.rec (apart (λ q → znots (injSuc q)) p)
                   (apart (λ q → znots (injSuc q)) p)))
  (λ p → Sum.rec (apart znots p) (Sum.rec (apart znots p) (apart znots p)))
  where
  apart : ∀ {a b} → (a ≡ b → ⊥) → n ≡ a → n ≡ b → ⊥
  apart ne p q = ne (sym p ∙ q)

hspace-exists-is-prop : (n : ℕ) → isProp (HSpaceExists n)
hspace-exists-is-prop n = squash₁

module With (P : ℕ → Type) (forget : ∀ n → P n → HSpaceExists n) where
  record Classification : Type₁ where
    field
      necessity : (n : ℕ) → HSpaceExists n → AllowedDimension n
      witness-0 : P 0
      witness-1 : P 1
      witness-3 : P 3
      witness-7 : P 7

    witness : ∀ n → AllowedDimension n → P n
    witness n (inl p) = subst P (sym p) witness-0
    witness n (inr (inl p)) = subst P (sym p) witness-1
    witness n (inr (inr (inl p))) = subst P (sym p) witness-3
    witness n (inr (inr (inr p))) = subst P (sym p) witness-7

  equiv-at : Classification → (n : ℕ) → HSpaceExists n ≃ AllowedDimension n
  equiv-at C n = propBiimpl→Equiv (hspace-exists-is-prop n) (allowed-dimension-is-prop n)
    (Classification.necessity C n) (λ a → forget n (Classification.witness C n a))

open With (λ n → HSpace (S₊∙ n)) (λ _ → ∣_∣₁) public
  renaming (Classification to HSpaceClassification; module Classification to HSpaceClassification)
