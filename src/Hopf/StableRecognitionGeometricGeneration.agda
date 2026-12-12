{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionGeometricGeneration where

-- The actual finite geometric comparison supplies the finite
-- recognition step.  The original finite outer induction then gives
-- exactly the original named generation map and degree.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Functions.Surjection using (isSurjection)
open import Hopf.StableRecognition using (χ)
import Hopf.StableRecognitionBorelActualComparisonStep as Step
import Hopf.StableRecognitionBorelActualInitialProduct as Initial
import Hopf.StableRecognitionBorelFiniteRecognition as Finite
import Hopf.StableRecognitionFiniteGenerationInduction as Induction

module At (m : ℕ) (positive : 0 < m) (Q : ℕ)
  (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q)) where
  recognition : (p : ℕ) → p ≤ suc Q → isEquiv (χ (suc m) p)
  recognition = Finite.At.WithPageSteps.FromInitial.recognition m positive Q
    (Step.At.step m positive Q)
    (Step.At.source-choice m positive Q)
    (Step.At.target-choice m positive Q)
    recognized (Initial.At.formula m positive Q recognized)

finite-step : Induction.FiniteStep
finite-step = At.recognition

opaque
  generation : (r : ℕ) → isSurjection (χ (3 + r) ((3 + r) + (2 + r)))
  generation = Induction.FromStep.generation finite-step
