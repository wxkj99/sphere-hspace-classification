{-# OPTIONS --safe #-}
module Hopf.StableRecognitionOffsetCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionMappingCoefficients using (height; height-sum)

stage-index : (M s p q : ℕ) → ℕ
stage-index M s p q = M ∸ (triangle s + q)

loop-index : (M s p q : ℕ) → ℕ
loop-index M s p q = M ∸ (s + (p + q + 3))

selected-a : ∀ {M s p q} (c : Coordinates M s p q)
  → stage-index M s p q ≡ Coordinates.a c
selected-a {s = s} {q = q} c =
  cong (_∸ (triangle s + q)) (sym (+-assoc (Coordinates.a c) (triangle s) q ∙ Coordinates.stage c))
  ∙ +∸ (Coordinates.a c) (triangle s + q)

selected-k : ∀ {M s p q} (c : Coordinates M s p q)
  → loop-index M s p q ≡ Coordinates.k c
selected-k {s = s} {p} {q} c =
  cong (_∸ (s + (p + q + 3)))
    (sym (+-assoc (Coordinates.k c) s (p + q + 3) ∙ Coordinates.degree c))
  ∙ +∸ (Coordinates.k c) (s + (p + q + 3))

private
  stage-shuffle : (amount a t q : ℕ) → ((amount + a) + t) + q ≡ amount + ((a + t) + q)
  stage-shuffle amount a t q = solveℕ!

  degree-shuffle : (amount k s p q : ℕ)
    → ((amount + k) + s) + (p + q + 3) ≡ amount + ((k + s) + (p + q + 3))
  degree-shuffle amount k s p q = solveℕ!

shift : ∀ {M s p q} (amount : ℕ) → Coordinates M s p q → Coordinates (amount + M) s p q
shift amount c .Coordinates.a = amount + Coordinates.a c
shift amount c .Coordinates.k = amount + Coordinates.k c
shift {s = s} {q = q} amount c .Coordinates.stage =
  stage-shuffle amount (Coordinates.a c) (triangle s) q ∙ cong (amount +_) (Coordinates.stage c)
shift {s = s} {p} {q} amount c .Coordinates.degree =
  degree-shuffle amount (Coordinates.k c) s p q ∙ cong (amount +_) (Coordinates.degree c)

shift-height : ∀ {M s p q} (amount : ℕ) → Coordinates M s p q → Coordinates (height amount M) s p q
shift-height amount c .Coordinates.a = height amount (Coordinates.a c)
shift-height amount c .Coordinates.k = height amount (Coordinates.k c)
shift-height {M} {s} {q = q} amount c .Coordinates.stage =
  cong (λ a → (a + triangle s) + q) (height-sum amount (Coordinates.a c))
  ∙ Coordinates.stage (shift amount c) ∙ sym (height-sum amount M)
shift-height {M} {s} {p} {q} amount c .Coordinates.degree =
  cong (λ k → (k + s) + (p + q + 3)) (height-sum amount (Coordinates.k c))
  ∙ Coordinates.degree (shift amount c) ∙ sym (height-sum amount M)
