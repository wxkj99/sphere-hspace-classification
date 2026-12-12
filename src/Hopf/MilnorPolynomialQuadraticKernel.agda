{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialQuadraticKernel where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialLinearCoordinates as Coordinates
import Hopf.MilnorPolynomialLinearResidues as LinearResidues
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialClosedIntegration as Integration
import Hopf.MilnorPolynomialDerivativeProduct as Product
import Hopf.MilnorPolynomialStepDerivative as StepDerivative
import Hopf.MilnorZetaProfileDerivativeVariables as Variables
import Hopf.MilnorPolynomialSecondBlocks as Blocks
import Hopf.MilnorPolynomialResidueProduct as ResidueProduct
import Hopf.MilnorZetaProfileSums as Sums
open import Hopf.MilnorPrefixMasks using (zeroMask)
open import Hopf.MilnorZetaProfileSumNatural using (sum-hom)

-- The square-root coordinates e=(1,y_0,...,y_(m-1)) are linearly
-- independent over the subring obtained by squaring these m variables.
-- Differentiation reads each row plus column of a quadratic expression.
-- Symmetric off-diagonal terms then cancel in characteristic two.
module At (m r : ℕ) where
  open Coordinates.At m r
  module C = Coefficients.At N
  module L = LinearResidues.At m r
  module I = Integration.At m r
  module DP = Product.At N
  module SD = StepDerivative.At N
  module V = Variables.At N
  module B = Blocks.At N
  module RP = ResidueProduct.At N
  module R = CommRingStr (snd ring)
  module RT = RingTheory (CommRing→Ring ring)
  module SH = IsCommRingHom (snd (S.stepHom m))

  private
    linear-add : ∀ f g → linear (λ i → f i ⊞ g i) ≡ linear f ⊞ linear g
    linear-add f g = Sum.congruent (suc m) _ _ (λ i →
      cong (e i ⊗_) (SH.pres+ (f i) (g i)) ∙ R.·DistR+ (e i) (S.step m (f i)) (S.step m (g i)))
      ∙ Sum.add (suc m) (λ i → e i ⊗ S.step m (f i)) (λ i → e i ⊗ S.step m (g i))

    derivative-weights : ∀ i (f : Fin (suc m) → P)
      → Sum.sum (suc m) (λ k → D.derivative (yindex i) (e k) ⊗ f k) ≡ f (fs i)
    derivative-weights i f = cong₂ _⊞_
      (cong (_⊗ f fz) (V.on-one (yindex i)) ∙ RT.0LeftAnnihilates (f fz))
      (Sum.congruent m _ _ (λ k → cong (_⊗ f (fs k)) (I.root-variable i k)
        ∙ R.·Comm (Sum.pick (Sums.equal k i) one) (f (fs k)))
        ∙ Sum.delta (λ k → f (fs k)) i)
      ∙ unit-add (f (fs i))

    derivative-linear : ∀ i f → D.derivative (yindex i) (linear f) ≡ S.step m (f (fs i))
    derivative-linear i f = I.sum-derivative (yindex i) (suc m) (λ k → e k ⊗ S.step m (f k))
      ∙ Sum.congruent (suc m) _ _ (λ k → DP.Rule.leibniz (yindex i) (e k) (S.step m (f k))
        ∙ cong (D.derivative (yindex i) (e k) ⊗ S.step m (f k) ⊞_)
          (cong (e k ⊗_) (SD.on-step m (yindex i) (L.active i) (f k)) ∙ RT.0RightAnnihilates (e k))
        ∙ add-unit _)
      ∙ derivative-weights i (λ k → S.step m (f k))

    derivative-quadratic : ∀ i M
      → D.derivative (yindex i) (quadratic M)
        ≡ linear (M (fs i)) ⊞ linear (λ k → M k (fs i))
    derivative-quadratic i M = I.sum-derivative (yindex i) (suc m) (λ k → e k ⊗ linear (M k))
      ∙ Sum.congruent (suc m) _ _ (λ k → DP.Rule.leibniz (yindex i) (e k) (linear (M k))
        ∙ cong (D.derivative (yindex i) (e k) ⊗ linear (M k) ⊞_)
          (cong (e k ⊗_) (derivative-linear i (M k))))
      ∙ Sum.add (suc m) (λ k → D.derivative (yindex i) (e k) ⊗ linear (M k))
          (λ k → e k ⊗ S.step m (M k (fs i)))
      ∙ cong (_⊞ linear (λ k → M k (fs i))) (derivative-weights i (λ k → linear (M k)))

    recover : ∀ p q → p ⊞ q ≡ z → p ≡ q
    recover p q gone = sym (add-unit p) ∙ cong (p ⊞_) (sym (C.double q))
      ∙ add-assoc p q q ∙ cong (_⊞ q) gone ∙ unit-add q

  opaque
    symmetric : ∀ M → quadratic M ≡ z → ∀ i k → M i k ≡ M k i
    symmetric M gone = finish
      where
      row-column : ∀ i k → M (fs i) k ≡ M k (fs i)
      row-column i k = recover _ _ (L.zero-kernel
        (λ k → M (fs i) k ⊞ M k (fs i))
        (linear-add (M (fs i)) (λ k → M k (fs i))
          ∙ sym (derivative-quadratic i M) ∙ cong (D.derivative (yindex i)) gone ∙ D.zero (yindex i)) k)
      finish : ∀ i k → M i k ≡ M k i
      finish fz fz = refl
      finish fz (fs k) = sym (row-column k fz)
      finish (fs i) k = row-column i k

  private
    cancel-square : ∀ a x b → (a ⊞ x) ⊞ (x ⊞ b) ≡ a ⊞ b
    cancel-square a x b = sym (add-assoc a x (x ⊞ b))
      ∙ cong (a ⊞_) (add-assoc x x b ∙ cong (_⊞ b) (C.double x) ∙ unit-add b)

    symmetric-sum : ∀ n (F : Fin n → Fin n → P)
      → (∀ i k → F i k ≡ F k i)
      → Sum.sum n (λ i → Sum.sum n (F i)) ≡ Sum.sum n (λ i → F i i)
    symmetric-sum zero F symm = refl
    symmetric-sum (suc n) F symm =
      cong ((F fz fz ⊞ Sum.sum n (λ k → F fz (fs k))) ⊞_)
        (Sum.add n (λ i → F (fs i) fz) (λ i → Sum.sum n (λ k → F (fs i) (fs k))))
      ∙ cong (λ q → (F fz fz ⊞ Sum.sum n (λ k → F fz (fs k)))
          ⊞ (q ⊞ Sum.sum n (λ i → Sum.sum n (λ k → F (fs i) (fs k)))))
        (Sum.congruent n _ _ (λ i → symm (fs i) fz))
      ∙ cancel-square (F fz fz) (Sum.sum n (λ k → F fz (fs k)))
          (Sum.sum n (λ i → Sum.sum n (λ k → F (fs i) (fs k))))
      ∙ cong (F fz fz ⊞_) (symmetric-sum n (λ i k → F (fs i) (fs k)) (λ i k → symm (fs i) (fs k)))

    term : (Fin (suc m) → Fin (suc m) → P) → Fin (suc m) → Fin (suc m) → P
    term M i k = (e i ⊗ e k) ⊗ S.step m (M i k)

    expand : ∀ M → quadratic M ≡ Sum.sum (suc m) (λ i → Sum.sum (suc m) (term M i))
    expand M = Sum.congruent (suc m) _ _ λ i → Sum.multiply (suc m) (e i)
        (λ k → e k ⊗ S.step m (M i k))
      ∙ Sum.congruent (suc m) _ _ (λ k → R.·Assoc (e i) (e k) (S.step m (M i k)))

    diagonal-term : (Fin (suc m) → Fin (suc m) → P) → Fin (suc m) → P
    diagonal-term M fz = M fz fz
    diagonal-term M (fs i) = var (yindex i) ⊗ M (fs i) (fs i)

    diagonal-value : ∀ M i → term M i i ≡ S.step m (diagonal-term M i)
    diagonal-value M fz = cong (_⊗ S.step m (M fz fz)) (R.·IdL one) ∙ R.·IdL (S.step m (M fz fz))
    diagonal-value M (fs i) = cong (_⊗ S.step m (M (fs i) (fs i)))
        (sym (SD.variable-square m (yindex i) (L.active i)))
      ∙ sym (SH.pres· (var (yindex i)) (M (fs i) (fs i)))

    step-reflect-zero : ∀ p → S.step m p ≡ z → p ≡ z
    step-reflect-zero p gone = sym (B.block-include m (zeroMask m N) p)
      ∙ cong (B.B.block m (zeroMask m N)) (RP.include-zero m p ∙ gone)
      ∙ B.block-zero m (zeroMask m N)

  opaque
    diagonal-expression : ∀ M → (∀ i k → M i k ≡ M k i)
      → quadratic M ≡ S.step m (trace M)
    diagonal-expression M symm = expand M
      ∙ symmetric-sum (suc m) (term M) (λ i k → cong₂ _⊗_ (R.·Comm (e i) (e k))
          (cong (S.step m) (symm i k)))
      ∙ Sum.congruent (suc m) _ _ (diagonal-value M)
      ∙ sym (sum-hom (S.stepHom m) (suc m) (diagonal-term M))

    trace-zero : ∀ M → quadratic M ≡ z → trace M ≡ z
    trace-zero M gone = step-reflect-zero (trace M) (sym (diagonal-expression M (symmetric M gone)) ∙ gone)

    kernel : ∀ M → quadratic M ≡ z
      → ((∀ i k → M i k ≡ M k i) × (trace M ≡ z))
    kernel M gone = symmetric M gone , trace-zero M gone

    solve : (f : Fin (suc m) → P) → closed-expression f ≡ z
      → PT.∥ Σ[ b ∈ P ] ((i : Fin (suc m)) → D.derivative (index i) b ≡ f i) ∥₁
    solve f gone = I.solve f (λ i k → symmetric (jacobian f) gone k i) (trace-zero (jacobian f) gone)
