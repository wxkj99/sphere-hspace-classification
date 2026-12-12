{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondMixed where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.FinData.Base using (Fin)
open import Cubical.Algebra.CommRing
open import Hopf.MilnorFiniteProfiles using (unitVec)
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialDerivativeProduct as Product
import Hopf.MilnorZetaProfileDerivativeVariables as Variables
import Hopf.MilnorZetaProfileSums as Sums
import Hopf.MilnorPolynomialSecondOrder as Second

module At (N : ℕ) (i j : Fin N) where
  module P = Generators.At N
  module D = Derivative.At N
  module V = Variables.At N
  module S = Sums.At P.ring
  module L = Second.At N P.ring
  open CommRingStr (snd P.ring)

  mixed : P.P → P.P
  mixed p = D.derivative i (D.derivative j p)

  cross : P.P → P.P → P.P
  cross p q = (D.derivative i p · D.derivative j q)
    + (D.derivative j p · D.derivative i q)

  private
    shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    shuffle a b c d = sym (+Assoc a b (c + d)) ∙ cong (a +_)
      (+Assoc b c d ∙ cong (_+ d) (+Comm b c) ∙ sym (+Assoc c b d)) ∙ +Assoc a c (b + d)

    reorder : ∀ a b c d → (a + b) + (c + d) ≡ (d + a) + (c + b)
    reorder a b c d = cong ((a + b) +_) (+Comm c d)
      ∙ shuffle a b d c ∙ cong₂ _+_ (+Comm a d) (+Comm b c)

    pick-zero : ∀ b → D.derivative i (S.pick b 1r) ≡ 0r
    pick-zero false = D.zero i
    pick-zero true = V.on-one i

  opaque
    at-zero : mixed 0r ≡ 0r
    at-zero = cong (D.derivative i) (D.zero j) ∙ D.zero i

    at-one : mixed 1r ≡ 0r
    at-one = cong (D.derivative i) (V.on-one j) ∙ D.zero i

    additive : ∀ p q → mixed (p + q) ≡ mixed p + mixed q
    additive p q = cong (D.derivative i) (D.add j p q)
      ∙ D.add i (D.derivative j p) (D.derivative j q)

    product : ∀ p q → mixed (p · q) ≡ (p · mixed q + q · mixed p) + cross p q
    product p q = cong (D.derivative i) (Product.At.Rule.leibniz N j p q)
      ∙ D.add i (D.derivative j p · q) (p · D.derivative j q)
      ∙ cong₂ _+_ (Product.At.Rule.leibniz N i (D.derivative j p) q)
          (Product.At.Rule.leibniz N i p (D.derivative j q))
      ∙ reorder (mixed p · q) (D.derivative j p · D.derivative i q)
          (D.derivative i p · D.derivative j q) (p · mixed q)
      ∙ cong (λ t → (p · mixed q + t) + cross p q) (·Comm (mixed p) q)

    on-variable : ∀ k → mixed (P.monomial (unitVec k)) ≡ 0r
    on-variable k = cong (D.derivative i) (V.on-variable j k) ∙ pick-zero (Sums.equal j k)

  laws : L.Laws (λ p → p) cross mixed
  L.Laws.at-zero laws = at-zero
  L.Laws.at-one laws = at-one
  L.Laws.additive laws = additive
  L.Laws.product laws = product
