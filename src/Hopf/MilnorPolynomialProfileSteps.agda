{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialProfileSteps where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialReindex as Reindex
import Hopf.MilnorPolynomialReindexCoefficients as ReindexCoefficients
import Hopf.MilnorPolynomialCoefficients as Coefficients

module At (N : ℕ) where
  open Polynomial.At N
  module S = Scaling.At N
  module C = Coefficients.At N

  opaque
    previous : ∀ j p → S.profile (predℕ j) (S.step j p) ≡ S.profile j p
    previous zero p = cong (S.profile 0) (Reindex.Identity.identity N p)
    previous (suc j) p = S.next j p

    injective : ∀ j p q → S.profile j p ≡ S.profile j q → p ≡ q
    injective j = ReindexCoefficients.At.injective-map N N (Scaling.code j) (Scaling.code-injective j)

    read : ∀ j p v → C.coefficient (S.profile j p) (Scaling.code j v) ≡ C.coefficient p v
    read j = ReindexCoefficients.At.on-image N N (Scaling.code j) (Scaling.code-injective j)
