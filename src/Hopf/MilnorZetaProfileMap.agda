{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Algebra.CommRing
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorZetaProfileVariables as Variables

-- Freeze the actual profile homomorphism before specializing finite
-- algebraic arguments. Its value is still the specified ζ substitution.
module At (N : ℕ) where
  open Polynomial.At N

  opaque
    hom : (j : ℕ) → CommRingHom ring ring
    hom = Variables.At.profileHom N

  opaque
    unfolding hom
    value : (j : ℕ) (p : P) → fst (hom j) p ≡ Variables.At.profile N j p
    value j p = refl
