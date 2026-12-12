{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteLoopConcatenation where

-- Concatenate two finite blocks without swapping any loop variables.
-- The outer block is recursed first, so its sum and coefficient-height
-- identities compute at each successor.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω→)
import Hopf.StableRecognitionMappingCoefficients as Height

collect : (k l : ℕ) (Z : Pointed₀)
  → (Ω^ l) ((Ω^ k) Z) →∙ (Ω^ (l + k)) Z
collect k zero Z = id∙ ((Ω^ k) Z)
collect k (suc l) Z = Ω→ (collect k l Z)

degree : (k l q : ℕ)
  → Height.height k (Height.height l q) ≡ Height.height (l + k) q
degree k zero q = refl
degree k (suc l) q = degree k l (suc q)
