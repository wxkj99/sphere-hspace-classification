{-# OPTIONS --safe --lossy-unification #-}
module LW.StableOperation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed ; 0ₕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Steenrod.Base using (Sq ; SqIneq)
open import LW.CohBase
open import LW.StableVanishing using (raw-coefficient-zero)
open PlusBis

Sq∙ : (n i : ℕ) → i ≤ n → EM∙ ℤ/2 n →∙ EM∙ ℤ/2 (i +' n)
fst (Sq∙ n i p) = Sq n i p
snd (Sq∙ n i p) = raw-coefficient-zero n (i +' n) (SqIneq n i p)

SqRed : ∀ {ℓ} (n i : ℕ) → i ≤ n → {Z : Pointed ℓ}
  → coHomRed n ℤ/2 Z → coHomRed (i +' n) ℤ/2 Z
SqRed n i p = ST.map (λ f → Sq∙ n i p ∘∙ f)

opaque
  SqRed-forget : ∀ {ℓ} (n i : ℕ) (p : i ≤ n) {Z : Pointed ℓ} (x : coHomRed n ℤ/2 Z)
    → ST.map fst (SqRed n i p x) ≡ SqH n i p (ST.map fst x)
  SqRed-forget n i p = ST.elim (λ _ → isSetPathImplicit) (λ _ → refl)

  SqH-zero : ∀ {ℓ} (n i : ℕ) (p : i ≤ n) {W : Type ℓ}
    → SqH {Z = W} n i p (0ₕ n) ≡ 0ₕ (i +' n)
  SqH-zero n i p = cong ∣_∣₂ (funExt λ _ → snd (Sq∙ n i p))
