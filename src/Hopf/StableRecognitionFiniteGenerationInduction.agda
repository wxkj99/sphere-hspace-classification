{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteGenerationInduction where

-- The final finite outer induction has the ORIGINAL named chi map.
-- It consumes a finite geometric step with fibre coefficients only
-- through Q, and asks for the next base only through Q+1.  Supplying
-- that actual step is still required; this is not the missing theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; zero-<suc)
open import Cubical.Functions.Surjection using (isSurjection; isEquiv→isSurjection)
open import Hopf.StableRecognition using (χ)
import Hopf.StableRecognitionProjectiveGeneration as Projective

FiniteStep : Type
FiniteStep = (m : ℕ) → 0 < m → (Q : ℕ)
  → ((q : ℕ) → q ≤ Q → isEquiv (χ m q))
  → (p : ℕ) → p ≤ suc Q → isEquiv (χ (suc m) p)

module FromStep (step : FiniteStep) where
  module Window (R : ℕ) where
    -- At height n+1, the retained degree range is n+1+R.
    -- Every successor invocation uses exactly the predecessor range.
    recognition : (n d : ℕ) → d ≤ suc n + R → isEquiv (χ (suc n) d)
    recognition zero d bound = Projective.recognition d
    recognition (suc n) d bound =
      step (suc n) zero-<suc (suc n + R) (recognition n) d bound

  generation : (r : ℕ) → isSurjection (χ (3 + r) ((3 + r) + (2 + r)))
  generation r = isEquiv→isSurjection
    (Window.recognition (2 + r) (2 + r) ((3 + r) + (2 + r)) ≤-refl)
