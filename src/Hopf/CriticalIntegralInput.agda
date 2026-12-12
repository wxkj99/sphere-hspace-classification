{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralInput where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; isSetℕ)
open import Cubical.Foundations.Transport using (substCommSlice)
open Cubical.Data.Nat.PlusBis using (+'≡+; +'-comm)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Hopf.LoopingAction using (τ)
import Hopf.LoopPrimitive as Primitive
import Hopf.CriticalIntegralAdjunction as Adjunction
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBasePolynomial as Polynomial

open import Hopf.CriticalIntegralDescent public using (Descent; descents; G; input)
import Hopf.CriticalIntegralDescent as Tower
open Tower using (X; down; power-one)
private
  module Chain = Adjunction.Along X

module Chosen (D : Descent) where
  open Descent D

  open Tower.Chosen D public using (chain; descend)

  private
    inputs : ∀ n → S.H (n + 2) (typ (X n))
    inputs zero = input
    inputs (suc n) = subst (λ d → S.H d (typ (Loop.Space (n + 3))))
      (+-suc n 2) (Loop.bottom (n + 3))
    module Inputs = Chain.Inputs 2 inputs

    cover-step : ∀ n (e : Loop.LoopMap (n + 3))
      → S.pull (suc n + 2) (Loop.LoopMap.map e)
          (τ (Loop.Space (suc (n + 3))) (suc n + 2) (inputs (suc (suc n))))
        ≡ inputs (suc n)
    cover-step n e = sym (substCommSlice
        (λ d → S.H (suc d) (typ (Loop.Space (suc (n + 3)))))
        (λ d → S.H d (typ (Loop.Space (n + 3))))
        (λ d → down (n + 3) d e) (+-suc n 2) (Loop.bottom (suc (n + 3))))
      ∙ cong (subst (λ d → S.H d (typ (Loop.Space (n + 3)))) (+-suc n 2))
          (Loop.LoopMap.covers e)

    initial-cover : S.pull 2 (λ x → x) (τ (Loop.Space 3) 2 (inputs 1)) ≡ input
    initial-cover = cong (λ a → S.pull 2 (λ x → x) (τ (Loop.Space 3) 2 a))
      (substRefl {B = λ d → S.H d (typ (Loop.Space 3))} (Loop.bottom 3))
      ∙ Adjunction.pull-id 2 input

    covers : Inputs.Covers 10 chain
    covers = ((((((((((tt , initial-cover) , cover-step 0 e₃) , cover-step 1 e₄)
      , cover-step 2 e₅) , cover-step 3 e₆) , cover-step 4 e₇)
      , cover-step 5 e₈) , cover-step 6 e₉) , cover-step 7 e₁₀) , cover-step 8 e₁₁)

  opaque
    lower-input : Chain.lower 10 2 chain (Loop.bottom 12) ≡ input
    lower-input = cong (Chain.lower 10 2 chain)
      (sym (substRefl {B = λ d → S.H d (typ (Loop.Space 12))} (Loop.bottom 12)))
      ∙ Inputs.lower-values 10 chain covers

