{-# OPTIONS --safe #-}
module Hopf.StableRecognitionGridExponentTwo where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.Ring using (Ring)
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R

  outgoing : (s : ℕ) (E : G.Grid) → ((p q : ℕ) → ExponentTwo (E p q))
    → (p q : ℕ) → ExponentTwo (G.outgoing s E p q)
  outgoing s E two p q with ≤Dec (suc s) q
  ... | yes (b , row) = two (p Cubical.Data.Nat.+ suc (suc s)) b
  ... | no absent = λ x → refl
