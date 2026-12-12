module Hopf.CriticalBasePolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (if_then_else_)
open import Hopf.DetectorCartan using (even-row)
open import Hopf.HeightCycleParity using (choose-sym)
open import Hopf.CriticalEvaluationCore using (H; P; SuspP; yPow; σ)
open import Hopf.CriticalSuspensionAction using (square; suspend; sigma-square; sigma-reflects-zero)
open import Hopf.SquareStability using (sqClass)
open import Hopf.LoopingAction using (tag; tag-cast; untag)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.DetectorPowers using (powers-nonzero)
open import Cubical.Relation.Nullary using (¬_)

private
  d = doubleℕ
  degree : ∀ a b → d a + d b ≡ d (a + b)
  degree zero b = refl
  degree (suc a) b = cong (2 +_) (degree a b)
  top : ∀ a → square (d a) (tag (d a) (yPow a)) ≡ tag (d (a + a)) (yPow (a + a))
  top a = sym (tag-cast (degree a a) (sqClass (d a) (d a) (yPow a)))
    ∙ cong (tag (d (a + a))) (even-row a a ≤-refl (degree a a)
      ∙ cong (λ b → if b then yPow (a + a) else zeroH (d (a + a))) (sym (choose-sym 0 a)))

input : H 12 (SuspP 10)
input = σ 10 2 (yPow 1)

psi-output : H 16 (SuspP 10)
psi-output = σ 10 6 (yPow 3)

next-input : H 18 (SuspP 10)
next-input = σ 10 8 (yPow 4)

output : H 22 (SuspP 10)
output = σ 10 12 (yPow 6)

first-top : sqClass 12 2 input ≡ σ 10 4 (yPow 2)
first-top = untag 14 (sigma-square 10 2 2 (1 , refl) ≤-refl (yPow 1)
  ∙ cong (suspend 10) (top 1))

second-top : sqClass 14 4 (σ 10 4 (yPow 2)) ≡ next-input
second-top = untag 18 (sigma-square 10 4 4 (3 , refl) ≤-refl (yPow 2)
  ∙ cong (suspend 10) (top 2))

theta-input : sqClass 14 4 (sqClass 12 2 input) ≡ next-input
theta-input = untag 18
  (cong (square 4) (sigma-square 10 2 2 (1 , refl) ≤-refl (yPow 1)
    ∙ cong (suspend 10) (top 1))
  ∙ sigma-square 10 4 4 (3 , refl) ≤-refl (yPow 2)
  ∙ cong (suspend 10) (top 2))

psi-square : sqClass 16 6 psi-output ≡ output
psi-square = untag 22 (sigma-square 10 6 6 (5 , refl) ≤-refl (yPow 3)
  ∙ cong (suspend 10) (top 3))

output-nonzero : ¬ (output ≡ zeroH 22)
output-nonzero p = powers-nonzero 6 (sigma-reflects-zero 10 12 (11 , refl) (yPow 6) p)
