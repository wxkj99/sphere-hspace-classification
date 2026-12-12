{-# OPTIONS --safe --cubical --guardedness #-}
module MereHSpaceClassification where

open import Cubical.Foundations.Equiv using (_≃_; propBiimpl→Equiv)
open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; isSetℕ; znots; snotz)
open import Cubical.Data.Sum as Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Data.Empty as Empty
open import Cubical.HITs.PropositionalTruncation as PT using (∥_∥₁)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HSpace using (HSpace)
open import HSpaceMereClassification using
  (HSpaceExists; AllowedDimension; allowed-dimension-is-prop; hspace-exists-is-prop)

record MereClassification : Type₁ where
  field
    necessity : (n : ℕ) → HSpaceExists n → AllowedDimension n
    witness-0 : HSpaceExists 0
    witness-1 : HSpaceExists 1
    witness-3 : HSpaceExists 3
    witness-7 : HSpaceExists 7

open MereClassification

private
  transport-exists : ∀ {m n : ℕ} → m ≡ n → HSpaceExists n → HSpaceExists m
  transport-exists p h = PT.map (subst (λ k → HSpace (S₊∙ k)) (sym p)) h

  witness-at : (C : MereClassification) →
    (n : ℕ) → AllowedDimension n → HSpaceExists n
  witness-at C n (inl p) = transport-exists p (witness-0 C)
  witness-at C n (inr (inl p)) = transport-exists p (witness-1 C)
  witness-at C n (inr (inr (inl p))) = transport-exists p (witness-3 C)
  witness-at C n (inr (inr (inr p))) = transport-exists p (witness-7 C)

mere-equiv-at : (C : MereClassification) →
  (n : ℕ) → HSpaceExists n ≃ AllowedDimension n
mere-equiv-at C n = propBiimpl→Equiv (hspace-exists-is-prop n)
  (allowed-dimension-is-prop n) (necessity C n)
  (λ a → witness-at C n a)
