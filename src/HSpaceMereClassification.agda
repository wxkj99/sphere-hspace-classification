{-# OPTIONS --cubical --safe --guardedness #-}

module HSpaceMereClassification where

open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Empty as Empty
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; isSetℕ; znots; snotz)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)

HSpaceExists : ℕ → Type
HSpaceExists n = ∥ HSpace (S₊∙ n) ∥₁

AllowedDimension : ℕ → Type
AllowedDimension n =
  (n ≡ 0) ⊎ ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))

record HSpaceClassification : Type₁ where
  field
    necessity : (n : ℕ) → HSpaceExists n → AllowedDimension n
    witness-0 : HSpace (S₊∙ 0)
    witness-1 : HSpace (S₊∙ 1)
    witness-3 : HSpace (S₊∙ 3)
    witness-7 : HSpace (S₊∙ 7)

open HSpaceClassification

-- Equalities to distinct dimensions are disjoint; each equality is a
-- proposition because ℕ is a set.
allowed-dimension-is-prop : (n : ℕ) → isProp (AllowedDimension n)
allowed-dimension-is-prop n = isProp⊎ (isSetℕ n 0) positive no-zero
  where
  apart : ∀ {a b} → ¬ (a ≡ b) → n ≡ a → n ≡ b → Empty.⊥
  apart ne p q = ne (sym p ∙ q)

  no-zero : n ≡ 0 → (n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)) → Empty.⊥
  no-zero p = Sum.rec (apart znots p)
    (Sum.rec (apart znots p) (apart znots p))

  no-one : n ≡ 1 → (n ≡ 3) ⊎ (n ≡ 7) → Empty.⊥
  no-one p = Sum.rec (apart (λ q → znots (cong predℕ q)) p)
    (apart (λ q → znots (cong predℕ q)) p)

  positive : isProp ((n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7)))
  positive = isProp⊎ (isSetℕ n 1)
    (isProp⊎ (isSetℕ n 3) (isSetℕ n 7)
      (apart (λ p → znots (cong (λ n → predℕ (predℕ (predℕ n))) p))))
    no-one

private
  transport-at : ∀ {m n : ℕ} → m ≡ n → HSpace (S₊∙ n) → HSpace (S₊∙ m)
  transport-at p h = subst (λ k → HSpace (S₊∙ k)) (sym p) h

  witness-at : (C : HSpaceClassification) →
    (n : ℕ) → AllowedDimension n → HSpace (S₊∙ n)
  witness-at C n (inl p) = transport-at p (witness-0 C)
  witness-at C n (inr (inl p)) = transport-at p (witness-1 C)
  witness-at C n (inr (inr (inl p))) = transport-at p (witness-3 C)
  witness-at C n (inr (inr (inr p))) = transport-at p (witness-7 C)

hspace-exists-is-prop : (n : ℕ) → isProp (HSpaceExists n)
hspace-exists-is-prop n = PT.squash₁

-- Both sides are propositions; the reverse map uses the actual witnesses.
equiv-at : (C : HSpaceClassification) →
  (n : ℕ) → HSpaceExists n ≃ AllowedDimension n
equiv-at C n = propBiimpl→Equiv (hspace-exists-is-prop n)
  (allowed-dimension-is-prop n) (necessity C n)
  (λ a → PT.∣ witness-at C n a ∣₁)
