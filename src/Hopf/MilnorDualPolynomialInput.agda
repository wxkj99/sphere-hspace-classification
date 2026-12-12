{-# OPTIONS --safe #-}
module Hopf.MilnorDualPolynomialInput where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; sucn≠n)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; ≤-suc; <-weaken; <-irrefl; ≤SumRight)
open import Cubical.Data.Bool using (false)
open import Hopf.Dimensions using (pow2)
open import Hopf.RelationDual using (Dual; Closed)
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialRepresentation as Representation
import Hopf.MilnorPolynomialDualDescent as Descent
import Hopf.MilnorPolynomialProfileClassification as Classification
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorPolynomialSlice as Slice

-- Homogeneity is used only at this input boundary, to turn the
-- fixed-degree Dual equations into genuine polynomial equations.
module At (j d : ℕ) (f : Dual d) (closed : Closed (suc (suc j)) f) where
  row : ℕ
  row = suc (suc j)
  N : ℕ
  N = suc row + d
  module P = Polynomial.At N
  module R = Representation.At.Represent N d ≤SumRight
  module D = Descent.At N
  module C = Classification.At N
  module V = Variables.At N
  module A = Slice.At N

  opaque
    polynomial : P.P
    polynomial = R.polynomial f

    represents : ∀ a → P.evaluate d polynomial a ≡ Dual.eval f a
    represents = R.represents f

    low-powers : C.Low (suc j) polynomial
    low-powers i small = D.kills-polynomial d f polynomial (R.homogeneous f) represents i
      (closed i (≤-suc (<-weaken small))
        (λ same → <-irrefl (subst (_≤ suc j) (sym same) small)))

    at-row : A.action (pow2 row) polynomial ≡ P.z
    at-row = D.kills-polynomial d f polynomial (R.homogeneous f) represents row
      (closed row ≤-refl (λ same → sucn≠n (sym same)))

    normalized : Σ[ p ∈ P.P ] (V.profile (suc j) p ≡ polynomial)
    normalized = C.classify (suc j) polynomial low-powers

    normal : P.P
    normal = fst normalized

    normal-image : V.profile (suc j) normal ≡ polynomial
    normal-image = snd normalized

    normal-closed : A.action (pow2 row) (V.profile (suc j) normal) ≡ P.z
    normal-closed = cong (A.action (pow2 row)) normal-image ∙ at-row
