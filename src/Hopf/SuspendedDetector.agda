module Hopf.SuspendedDetector where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalEvaluationFiber as F
import Hopf.CriticalEvaluationSuspension as C
open import Hopf.LoopingAction using (τ)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.SuspendedDetectorLift as L
import Hopf.TestCoefficientInputs as Inputs

module At (k : ℕ) (high : 3 ≤ k) where
  module I = Inputs.At k high
  private
    module B = I.B
    module T = I.T
    m = B.m
    Y = F.Space k (suc m)
    positive : 1 ≤ m
    positive = subst (1 ≤_) (sym (double-as-sum I.h)) (≤-trans (pow2-positive k) ≤SumLeft)
    module Base = L.At k m positive (S.P , S.baseP 0)

  PrimaryZeros : Type
  PrimaryZeros = Base.Vanishing B.input

  -- Keep both actual maps, both covering paths, and both basepoint
  -- paths in the same truncation. The transfer uses precisely that g₀.
  PointedPair : Type
  PointedPair = Σ[ pair ∈ I.LiftPair ] (I.LiftPair.g₀ pair (S.baseP 0) ≡ S.f₀ k m)

  private
    assemble : Base.PointedLift B.input → F.LoopMap k m → PointedPair
    assemble ((g₀ , point₀) , cov₀) Lm = pair , point₀
      where
      e = F.LoopMap.map Lm
      eg : S.P → fst (Ω Y)
      eg z = e (g₀ z)
      evaluate : ∀ d (a : S.H (suc d) (fst Y)) →
        S.pull (suc d) (C.adj Y eg) a ≡ C.up d (S.pull d g₀ (S.pull d e (τ Y d a)))
      evaluate d a = C.adj-evaluation Y eg d a ∙ cong (C.up d) (sym (pull-comp d g₀ e (τ Y d a)))
      pair : I.LiftPair
      pair .I.LiftPair.g₀ = g₀
      pair .I.LiftPair.covers₀ = cov₀
      pair .I.LiftPair.g = C.adj Y eg
      pair .I.LiftPair.pointed = refl
      pair .I.LiftPair.covers = evaluate m (S.u k (suc m))
        ∙ cong (C.up m) (cong (S.pull m g₀) (F.loop-covers k m Lm) ∙ cov₀)
      pair .I.LiftPair.transfer r _ _ low θ = evaluate (m + r) θ
        ∙ cong (C.up (m + r)) (low (S.pull (m + r) e (τ Y (m + r) θ))) ∙ C.up-zero (m + r)

  pointed-pairs : PrimaryZeros → PT.∥ PointedPair ∥₁
  pointed-pairs zeros = PT.rec PT.squash₁ (λ b → PT.map (assemble b) (F.loop-map k m))
    (Base.pointed-lift B.input zeros)

  pairs : PrimaryZeros → PT.∥ I.LiftPair ∥₁
  pairs zeros = PT.map fst (pointed-pairs zeros)
