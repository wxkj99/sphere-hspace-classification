{-# OPTIONS --safe #-}
module Hopf.MilnorZetaSecondKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorPolynomialMixedSupport as Support
import Hopf.MilnorPolynomialSecondIdentify as Identify
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorZetaSecondDescent as Descent

-- The actual second action has unique finite coordinates one profile
-- lower.  Reading its distinct pair residues gives every mixed partial
-- derivative in the active prefix; zero action therefore kills them all.
module At (N k : ℕ) where
  module P = Polynomial.At N
  module A = Slice.At N
  module V = Variables.At N
  module D = Descent.At N k
  module I = Identify.At.With N (suc k) D.raw D.raw-laws D.variable-even

  opaque
    kernel : (p : P.P)
      → A.action (pow2 (suc (suc k))) (V.profile (suc k) p) ≡ P.z
      → Support.At.MixedZero N (suc (suc k)) p
    kernel p vanishes = I.kernel p (D.zero-kernel p vanishes)
