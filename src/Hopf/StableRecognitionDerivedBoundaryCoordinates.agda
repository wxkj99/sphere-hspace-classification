{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedBoundaryCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionDerivedCoordinates

selected-a : ∀ {D s p q} (c : Coordinates (offset D) s p q)
  → stage-index D s p q ≡ Coordinates.a c
selected-a {s = s} {q = q} c =
  cong (_∸ (triangle s + q)) (sym (shape ∙ Coordinates.stage c))
  ∙ +∸ (Coordinates.a c) (triangle s + q)
  where
  shape : Coordinates.a c + (triangle s + q) ≡ (Coordinates.a c + triangle s) + q
  shape = +-assoc (Coordinates.a c) (triangle s) q

selected-k : ∀ {D s p q} (c : Coordinates (offset D) s p q)
  → loop-index D s p q ≡ Coordinates.k c
selected-k {s = s} {p} {q} c =
  cong (_∸ (s + (p + q + 3))) (sym (shape ∙ Coordinates.degree c))
  ∙ +∸ (Coordinates.k c) (s + (p + q + 3))
  where
  shape : Coordinates.k c + (s + (p + q + 3)) ≡ (Coordinates.k c + s) + (p + q + 3)
  shape = +-assoc (Coordinates.k c) s (p + q + 3)

incoming-stage : (s a : ℕ) → source-stage s a ≡ target-stage (suc s) a
incoming-stage s a = source-stage-formula s a
  ∙ cong (a +_) (sym (before-successor s)) ∙ sym (target-stage-formula (suc s) a)

private
  upper-pi-shape : (s k : ℕ) → suc (suc ((suc (suc k)) + s)) ≡ k + suc s + 3
  upper-pi-shape s k = solveℕ!

upper-pi : (s k : ℕ)
  → suc (suc (homotopy-index s (suc (suc k)))) ≡ k + suc s + 3
upper-pi s k = cong (λ t → suc (suc t))
  (homotopy-index-formula s (suc (suc k))) ∙ upper-pi-shape s k

incoming-below : ∀ {M s p q} (c : Coordinates M (suc s) p q) → p ≤ suc s
  → source-stage s (Coordinates.a c) ≤ suc (suc (homotopy-index s (suc (suc (Coordinates.k c)))))
incoming-below {s = s} c column = subst2 _≤_
  (sym (incoming-stage s (Coordinates.a c) ∙ target-column c))
  (sym (upper-pi s (Coordinates.k c)))
  (≤-+ʳ {k = 3} (≤-+ˡ {k = Coordinates.k c} column))

outgoing-above : ∀ {M s p q} (c : Coordinates M (suc s) p q) → q ≤ s
  → M < source-stage s (suc (s + suc (s + Coordinates.a c)))
outgoing-above c height = k-target-high (center c) height
