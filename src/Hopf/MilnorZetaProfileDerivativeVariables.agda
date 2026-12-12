{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileDerivativeVariables where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true; if_then_else_; false≢true)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.Vec.Base using (Vec; _∷_; replicate; lookup)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialDerivativeMonomial as Monomial
open import Hopf.MilnorFiniteProfiles using (unitVec)
import Hopf.MilnorZetaProfileSums as Sums
open Sums using (equal)

private
  lookup-repeat : ∀ {N} (i : Fin N) (n : ℕ) → lookup i (replicate n) ≡ n
  lookup-repeat fz n = refl
  lookup-repeat (fs i) n = lookup-repeat i n

  lookup-self : ∀ {N} (i : Fin N) → lookup i (unitVec i) ≡ 1
  lookup-self fz = refl
  lookup-self (fs i) = lookup-self i

  lower-self : ∀ {N} (i : Fin N) → Monomial.lower i (unitVec i) ≡ replicate 0
  lower-self fz = refl
  lower-self (fs i) = cong (0 ∷_) (lower-self i)

  lookup-unit : ∀ {N} (i k : Fin N) → lookup i (unitVec k) ≡ (if equal i k then 1 else 0)
  lookup-unit fz fz = refl
  lookup-unit fz (fs k) = refl
  lookup-unit (fs i) fz = lookup-repeat i 0
  lookup-unit (fs i) (fs k) = lookup-unit i k

  equal-path : ∀ {N} (i k : Fin N) → equal i k ≡ true → i ≡ k
  equal-path fz fz e = refl
  equal-path fz (fs k) e = Empty.rec (false≢true e)
  equal-path (fs i) fz e = Empty.rec (false≢true e)
  equal-path (fs i) (fs k) e = cong fs (equal-path i k e)

module At (N : ℕ) where
  module P = Generators.At N
  module D = Derivative.At N
  module M = Monomial.At N
  module R = CommRingStr (snd P.ring)
  module S = Sums.At P.ring

  private
    partial-self : ∀ i → M.monomial-partial i (unitVec i) ≡ R.1r
    partial-self i = cong (λ k → M.scale (Gradient.bit k) (P.monomial (Monomial.lower i (unitVec i))))
      (lookup-self i) ∙ cong P.monomial (lower-self i)

    partial-variable : ∀ i k → M.monomial-partial i (unitVec k) ≡ S.pick (equal i k) R.1r
    partial-variable i k = choose (equal i k) refl
      where
      choose : ∀ b → equal i k ≡ b → M.monomial-partial i (unitVec k) ≡ S.pick (equal i k) R.1r
      choose false e = cong (λ n → M.scale (Gradient.bit n) (P.monomial (Monomial.lower i (unitVec k))))
        (lookup-unit i k ∙ cong (λ b → if b then 1 else 0) e)
        ∙ sym (cong (λ b → S.pick b R.1r) e)
      choose true e = cong (λ l → M.monomial-partial l (unitVec k)) (equal-path i k e)
        ∙ partial-self k ∙ sym (cong (λ b → S.pick b R.1r) e)

  opaque
    on-variable : ∀ i k → D.derivative i (P.monomial (unitVec k)) ≡ S.pick (equal i k) R.1r
    on-variable i k = M.on-monomial i (unitVec k) ∙ partial-variable i k

    on-one : ∀ i → D.derivative i R.1r ≡ R.0r
    on-one i = M.on-monomial i (replicate 0)
      ∙ cong (λ n → M.scale (Gradient.bit n) (P.monomial (Monomial.lower i (replicate 0))))
        (lookup-repeat i 0)
