{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ)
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

-- Only nine lower loop comparisons are used; no infinite coherent
-- tower is chosen. The first adjunction starts on Ω Space 3 itself.
record Descent : Type where
  field
    e₃ : Loop.LoopMap 3
    e₄ : Loop.LoopMap 4
    e₅ : Loop.LoopMap 5
    e₆ : Loop.LoopMap 6
    e₇ : Loop.LoopMap 7
    e₈ : Loop.LoopMap 8
    e₉ : Loop.LoopMap 9
    e₁₀ : Loop.LoopMap 10
    e₁₁ : Loop.LoopMap 11

descents : PT.∥ Descent ∥₁
descents = PT.rec PT.squash₁ (λ a →
  PT.rec PT.squash₁ (λ b →
  PT.rec PT.squash₁ (λ c →
  PT.rec PT.squash₁ (λ d →
  PT.rec PT.squash₁ (λ e →
  PT.rec PT.squash₁ (λ f →
  PT.rec PT.squash₁ (λ g →
  PT.rec PT.squash₁ (λ h →
  PT.map (λ i → record { e₃ = a; e₄ = b; e₅ = c; e₆ = d; e₇ = e;
    e₈ = f; e₉ = g; e₁₀ = h; e₁₁ = i }) (Loop.At.loop-map 9))
    (Loop.At.loop-map 8)) (Loop.At.loop-map 7)) (Loop.At.loop-map 6))
    (Loop.At.loop-map 5)) (Loop.At.loop-map 4)) (Loop.At.loop-map 3))
    (Loop.At.loop-map 2)) (Loop.At.loop-map 1)

G : Pointed₀
G = Ω (Loop.Space 3)

input : S.H 2 (typ G)
input = τ (Loop.Space 3) 2 (Loop.bottom 3)

X : ℕ → Pointed₀
X zero = G
X (suc n) = Loop.Space (n + 3)
module Chain = Adjunction.Along X

down : ∀ n d → Loop.LoopMap n → S.H (suc d) (typ (Loop.Space (suc n)))
  → S.H d (typ (Loop.Space n))
down n d e a = S.pull d (Loop.LoopMap.map e) (τ (Loop.Space (suc n)) d a)

step-bottom : ∀ n (e : Loop.LoopMap n) a → a ≡ Loop.bottom (suc n)
  → down n n e a ≡ Loop.bottom n
step-bottom n e a p = cong (down n n e) p ∙ Loop.LoopMap.covers e

fixed : ∀ n (p : n ≡ n) (x : S.H n S.P) → subst (λ d → S.H d S.P) p x ≡ x
fixed n p x = cong (λ q → subst (λ d → S.H d S.P) q x) (isSetℕ n n p refl)
  ∙ substRefl {B = λ d → S.H d S.P} x

power-one : S.yPow 1 ≡ S.y
power-one = cong (subst (λ d → S.H d S.P) (+'≡+ 2 0)) (Cup.⌣-1ₕ {G'' = ℤ/2Ring} 2 S.y)
  ∙ fixed 2 (+'≡+ 2 0) (subst (λ d → S.H d S.P) (+'-comm 0 2) S.y)
  ∙ fixed 2 (+'-comm 0 2) S.y

module Chosen (D : Descent) where
  open Descent D

  chain : Chain.Chain 10
  chain = ((((((((((tt , (λ x → x)) , Loop.LoopMap.map e₃) , Loop.LoopMap.map e₄)
    , Loop.LoopMap.map e₅) , Loop.LoopMap.map e₆) , Loop.LoopMap.map e₇)
    , Loop.LoopMap.map e₈) , Loop.LoopMap.map e₉) , Loop.LoopMap.map e₁₀)
    , Loop.LoopMap.map e₁₁)

  descend : S.H 16 (typ (Loop.Space 12)) → S.H 7 (typ (Loop.Space 3))
  descend a = down 3 7 e₃ (down 4 8 e₄ (down 5 9 e₅ (down 6 10 e₆
    (down 7 11 e₇ (down 8 12 e₈ (down 9 13 e₉ (down 10 14 e₁₀ (down 11 15 e₁₁ a))))))))

