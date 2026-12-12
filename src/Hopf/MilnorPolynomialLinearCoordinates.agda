{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialLinearCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.FinData.Base using (Fin; weakenFin) renaming (zero to fz; suc to fs)
open import Hopf.MilnorFiniteProfiles using (unitVec)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorFinitePrefixSum as Prefix
import Hopf.MilnorZetaProfileSums as Sums

-- m square roots y_0,...,y_(m-1), followed by the unsquared
-- integration coordinate x_m and r arbitrary polynomial parameters.
module At (m r : ℕ) where
  N : ℕ
  N = suc m +ℕ r
  open Polynomial.At N public
  module D = Derivative.At N
  module S = Scaling.At N
  module Sum = Sums.At ring

  index : Fin (suc m) → Fin N
  index = Prefix.left

  yindex : Fin m → Fin N
  yindex i = index (weakenFin i)

  var : Fin N → P
  var i = monomial (unitVec i)

  e : Fin (suc m) → P
  e fz = one
  e (fs i) = var (yindex i)

  linear : (Fin (suc m) → P) → P
  linear f = Sum.sum (suc m) (λ i → e i ⊗ S.step m (f i))

  quadratic : (Fin (suc m) → Fin (suc m) → P) → P
  quadratic f = Sum.sum (suc m) (λ i → e i ⊗ linear (f i))

  jacobian : (Fin (suc m) → P) → Fin (suc m) → Fin (suc m) → P
  jacobian f i k = D.derivative (index k) (f i)

  closed-expression : (Fin (suc m) → P) → P
  closed-expression f = quadratic (jacobian f)

  trace : (Fin (suc m) → Fin (suc m) → P) → P
  trace f = f fz fz ⊞ Sum.sum m (λ i → var (yindex i) ⊗ f (fs i) (fs i))
