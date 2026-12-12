{-# OPTIONS --safe #-}
module Hopf.StableRecognitionGridMapInverseLaws where

-- Keep the decision on a first-quadrant neighbor generic in the ring.
-- Thus a specified inverse family induces the actual inverse on each
-- neighboring module, including the genuine zero boundary module.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Hopf.StableRecognitionFiniteComparisonGrid as Grid

module Over {ℓ : Level} (R : Ring ℓ) where
  module G = Grid.FiniteGrid R

  incoming-section : (s : ℕ) {E F : G.Grid}
    (f : G.GridMap E F) (g : G.GridMap F E) (p q : ℕ)
    → ((a : ℕ) → a + suc (suc s) ≡ p → ∀ x
      → fst (f a (q + suc s)) (fst (g a (q + suc s)) x) ≡ x)
    → ∀ x → fst (G.incoming-map s f p q) (fst (G.incoming-map s g p q) x) ≡ x
  incoming-section s f g p q law x with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = law a position x
  ... | no _ = refl

  incoming-retract : (s : ℕ) {E F : G.Grid}
    (f : G.GridMap E F) (g : G.GridMap F E) (p q : ℕ)
    → ((a : ℕ) → a + suc (suc s) ≡ p → ∀ x
      → fst (g a (q + suc s)) (fst (f a (q + suc s)) x) ≡ x)
    → ∀ x → fst (G.incoming-map s g p q) (fst (G.incoming-map s f p q) x) ≡ x
  incoming-retract s f g p q law x with ≤Dec (suc (suc s)) p
  ... | yes (a , position) = law a position x
  ... | no _ = refl

  outgoing-section : (s : ℕ) {E F : G.Grid}
    (f : G.GridMap E F) (g : G.GridMap F E) (p q : ℕ)
    → ((b : ℕ) → b + suc s ≡ q → ∀ x
      → fst (f (p + suc (suc s)) b) (fst (g (p + suc (suc s)) b) x) ≡ x)
    → ∀ x → fst (G.outgoing-map s f p q) (fst (G.outgoing-map s g p q) x) ≡ x
  outgoing-section s f g p q law x with ≤Dec (suc s) q
  ... | yes (b , position) = law b position x
  ... | no _ = refl

  outgoing-retract : (s : ℕ) {E F : G.Grid}
    (f : G.GridMap E F) (g : G.GridMap F E) (p q : ℕ)
    → ((b : ℕ) → b + suc s ≡ q → ∀ x
      → fst (g (p + suc (suc s)) b) (fst (f (p + suc (suc s)) b) x) ≡ x)
    → ∀ x → fst (G.outgoing-map s g p q) (fst (G.outgoing-map s f p q) x) ≡ x
  outgoing-retract s f g p q law x with ≤Dec (suc s) q
  ... | yes (b , position) = law b position x
  ... | no _ = refl
