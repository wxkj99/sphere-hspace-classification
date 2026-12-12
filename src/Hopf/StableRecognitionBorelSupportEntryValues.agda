{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelSupportEntryValues where

-- Evaluate the original supported bit extension on either side of its
-- actual finite bound.  Keep the dependent decision confined to Bool;
-- consumers can map these equalities into large cohomology carriers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sigma using (Σ≡Prop)
import Cubical.Data.SumFin as Fin
import Cubical.Data.FinData as Digit
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2)
import Hopf.StableRecognitionBorelSupport as Support

module On (X : Type) (N : ℕ) (enumeration : X ≃ Fin.Fin N)
  (Q : ℕ) (weight : X → ℕ) (positive : (x : X) → 0 < weight x) where
  private module S = Support.On X N enumeration Q weight positive

  present : (c : S.Choices) (x : X) (j : Digit.Fin (suc Q))
    (bound : pow2 (Digit.toℕ j) · weight x ≤ Q)
    → S.extend-entry c x j ≡ c ((x , j) , bound)
  present c x j bound with ≤Dec (pow2 (Digit.toℕ j) · weight x) Q
  ... | yes actual = cong c (Σ≡Prop (λ _ → isProp≤) refl)
  ... | no bad = Empty.rec (bad bound)

  absent : (c : S.Choices) (x : X) (j : Digit.Fin (suc Q))
    → ¬ (pow2 (Digit.toℕ j) · weight x ≤ Q)
    → S.extend-entry c x j ≡ false
  absent c x j outside with ≤Dec (pow2 (Digit.toℕ j) · weight x) Q
  ... | yes bound = Empty.rec (outside bound)
  ... | no _ = refl
