{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialMixedSupport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_)
open import Cubical.Data.Bool using (Bool; false)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Relation.Nullary using (¬_)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPrefixSquarefree as Squarefree
import Hopf.MilnorPrefixDerivativeBlocks as Blocks
import Hopf.PolynomialGradientParity as Gradient
open import Hopf.MilnorPrefixParity using (Mask; join)
open import Hopf.MilnorPrefixMasks using (zeroMask)
open import Hopf.MilnorPrefixMaskSingles using (single)

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module D = Derivative.At N
  module S = Squarefree.At Bool false
  module B = Blocks.At Bool false
  module G = Gradient.Ordinary Bool false

  MixedZero : ℕ → P → Type
  MixedZero m p = (i k : Fin N) → toℕ i < m → toℕ k < m → ¬ (i ≡ k)
    → D.derivative i (D.derivative k p) ≡ z

  opaque
    blocks-mixed : ∀ m p → MixedZero m p → ∀ v → S.MixedZero m (B.block m (C.coefficient p) v)
    blocks-mixed m p mixed v i k si sk apart s = sym (B.mixed m i k si sk (C.coefficient p) v s)
      ∙ sym (cong (λ f → G.δ i f (join m v s)) (funExt (D.coefficient-derivative k p)))
      ∙ sym (D.coefficient-derivative i (D.derivative k p) (join m v s))
      ∙ cong (λ q → C.coefficient q (join m v s)) (mixed i k si sk apart)

    sparse : ∀ m p → MixedZero m p → ∀ v s → ¬ (s ≡ zeroMask m N)
      → ((i : Fin N) (small : toℕ i < m) → ¬ (s ≡ single m i small))
      → C.coefficient p (join m v s) ≡ false
    sparse m p mixed v s nonempty absent = S.sparse m N (B.block m (C.coefficient p) v)
      (blocks-mixed m p mixed v) s nonempty absent
