{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridOutgoingBilinearCoordinates where

-- Extend the checked positive-neighbor multiplication formula to an
-- arbitrary equal column.  All path-iso coordinates remain literal;
-- Nat path uniqueness only identifies proofs of the same equations.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridOutgoingInto as Into
import Hopf.StableRecognitionGridPositiveCoordinates as Positive

module Over (R : Ring ℓ-zero) where
  private
    module G = Grid.FiniteGrid R
    module O = Into.Over R
    module P = Positive.Over R

  module At (s cap : ℕ) (E : G.Grid)
    (product : (p q r u : ℕ) → (p + r) + (q + u) ≤ cap
      → Bilinear (E p q) (E r u) (E (p + r) (q + u)))
    (p q r u : ℕ) where
    private
      t = suc s
      pc = p + suc (suc s)
      rc = r + suc (suc s)

    left-column : pc + r ≡ (p + r) + suc (suc s)
    left-column = solveℕ!

    right-column : p + rc ≡ (p + r) + suc (suc s)
    right-column = solveℕ!

    left-row : (b : ℕ) → b + t ≡ q → (b + u) + t ≡ q + u
    left-row b row = shuffle ∙ cong (_+ u) row
      where
      shuffle : (b + u) + t ≡ (b + t) + u
      shuffle = solveℕ!

    right-row : (b : ℕ) → b + t ≡ u → (q + b) + t ≡ q + u
    right-row b row = shuffle ∙ cong (q +_) row
      where
      shuffle : (q + b) + t ≡ q + (b + t)
      shuffle = solveℕ!

    module Left (lc : Bilinear (G.outgoing s E p q) (E r u) (G.outgoing s E (p + r) (q + u)))
      (standard : (b : ℕ) (row : b + t ≡ q) (bound : (pc + r) + (b + u) ≤ cap)
        (x : fst (E pc b)) (y : fst (E r u))
        → Bilinear.value lc (fst (LinearIso.backward (P.outgoing s E p q (b , row))) x) y
          ≡ fst (O.into s E (p + r) (q + u) (pc + r) (b + u) left-column (left-row b row))
            (Bilinear.value (product pc b r u bound) x y)) where

      value : (b : ℕ) (row : b + t ≡ q) (c : ℕ) (column : c ≡ pc)
        (out-column : c + r ≡ (p + r) + suc (suc s))
        (out-row : (b + u) + t ≡ q + u) (bound : (c + r) + (b + u) ≤ cap)
        (x : fst (E c b)) (y : fst (E r u))
        → Bilinear.value lc (fst (O.into s E p q c b column row) x) y
          ≡ fst (O.into s E (p + r) (q + u) (c + r) (b + u) out-column out-row)
            (Bilinear.value (product c b r u bound) x y)
      value b row c column = J
        (λ c path → (out-column : c + r ≡ (p + r) + suc (suc s))
          (out-row : (b + u) + t ≡ q + u) (bound : (c + r) + (b + u) ≤ cap)
          (x : fst (E c b)) (y : fst (E r u))
          → Bilinear.value lc (fst (O.into s E p q c b (sym path) row) x) y
            ≡ fst (O.into s E (p + r) (q + u) (c + r) (b + u) out-column out-row)
              (Bilinear.value (product c b r u bound) x y))
        (λ out-column out-row bound x y →
          cong (λ z → Bilinear.value lc z y) (O.same-column s E p q b row x)
          ∙ standard b row bound x y
          ∙ cong₂ (λ a b' → fst (O.into s E (p + r) (q + u) (pc + r) (b + u) a b')
                (Bilinear.value (product pc b r u bound) x y))
              (isSetℕ _ _ left-column out-column) (isSetℕ _ _ (left-row b row) out-row))
        (sym column)

    module Right (cl : Bilinear (E p q) (G.outgoing s E r u) (G.outgoing s E (p + r) (q + u)))
      (standard : (b : ℕ) (row : b + t ≡ u) (bound : (p + rc) + (q + b) ≤ cap)
        (x : fst (E p q)) (y : fst (E rc b))
        → Bilinear.value cl x (fst (LinearIso.backward (P.outgoing s E r u (b , row))) y)
          ≡ fst (O.into s E (p + r) (q + u) (p + rc) (q + b) right-column (right-row b row))
            (Bilinear.value (product p q rc b bound) x y)) where

      value : (b : ℕ) (row : b + t ≡ u) (c : ℕ) (column : c ≡ rc)
        (out-column : p + c ≡ (p + r) + suc (suc s))
        (out-row : (q + b) + t ≡ q + u) (bound : (p + c) + (q + b) ≤ cap)
        (x : fst (E p q)) (y : fst (E c b))
        → Bilinear.value cl x (fst (O.into s E r u c b column row) y)
          ≡ fst (O.into s E (p + r) (q + u) (p + c) (q + b) out-column out-row)
            (Bilinear.value (product p q c b bound) x y)
      value b row c column = J
        (λ c path → (out-column : p + c ≡ (p + r) + suc (suc s))
          (out-row : (q + b) + t ≡ q + u) (bound : (p + c) + (q + b) ≤ cap)
          (x : fst (E p q)) (y : fst (E c b))
          → Bilinear.value cl x (fst (O.into s E r u c b (sym path) row) y)
            ≡ fst (O.into s E (p + r) (q + u) (p + c) (q + b) out-column out-row)
              (Bilinear.value (product p q c b bound) x y))
        (λ out-column out-row bound x y →
          cong (Bilinear.value cl x) (O.same-column s E r u b row y)
          ∙ standard b row bound x y
          ∙ cong₂ (λ a b' → fst (O.into s E (p + r) (q + u) (p + rc) (q + b) a b')
                (Bilinear.value (product p q rc b bound) x y))
              (isSetℕ _ _ right-column out-column) (isSetℕ _ _ (right-row b row) out-row))
        (sym column)
