{-# OPTIONS --safe #-}
module Hopf.Conclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; suc; injSuc)
open import Cubical.Data.Int using (ℤ; pos; isEven)
open import Cubical.Data.Bool using (true; false; true≢false)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.Invariant
open import Hopf.Dimensions

Odd Even : ℤ → Type
Odd h = isEven h ≡ false
Even h = isEven h ≡ true

Primary Secondary : Type
Primary = (k : ℕ) → ¬ Power (2 + k) → (f : AttachingMap k) → Even (H k f)
Secondary = (k : ℕ) → Large (2 + k) → (f : AttachingMap k) → Even (H k f)

private
  incompatible : {h : ℤ} → Even h → Odd h → Empty.⊥
  incompatible {h} even odd = true≢false (sym even ∙ odd)

-- The main implication has no further topological or classical input.
conclude : Primary → Secondary → (k : ℕ) (f : AttachingMap k)
         → Odd (H k f) → Allowed (2 + k)
conclude prim sec k f odd with classify k
... | inl allowed = allowed
... | inr (inl nonpower) = Empty.rec (incompatible {H k f} (prim k nonpower f) odd)
... | inr (inr large)    = Empty.rec (incompatible {H k f} (sec k large f) odd)

-- n = 1 + k, d = n + 1. This does not extend the invariant to d = 1.
AllowedPred : ℕ → Type
AllowedPred n = (n ≡ 1) ⊎ ((n ≡ 3) ⊎ (n ≡ 7))

lowerAllowed : ∀ {n} → Allowed (suc n) → AllowedPred n
lowerAllowed(inl p)       = inl (injSuc p)
lowerAllowed(inr (inl p)) = inr (inl (injSuc p))
lowerAllowed(inr (inr p)) = inr (inr (injSuc p))

one-is-odd : ∀ {h} → h ≡ pos 1 → Odd h
one-is-odd p = cong isEven p
