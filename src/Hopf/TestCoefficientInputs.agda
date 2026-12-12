module Hopf.TestCoefficientInputs where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_)
import Hopf.CriticalEvaluationCore as S
import Hopf.ActionLaws as W
import Hopf.Algebra as A

module At (k : ℕ) (high : 3 ≤ k) where
  h = A.pow2 k
  k≥2 : 2 ≤ k
  k≥2 = ≤-trans ≤-sucℕ high
  module T = S.Critical k 1 k≥2
  module B = S.Critical k 0 k≥2
  Y = S.SuspP 1
  LowValues : Type
  LowValues = (g₀ : S.P → S.F k B.m) → S.pull B.m g₀ (S.u k B.m) ≡ B.input
    → (e : ℕ) → 0 < e → e < h → (η : S.H (B.m + e) (S.F k B.m))
    → S.pull (B.m + e) g₀ η ≡ W.zeroH (B.m + e)
  record LiftPair : Type where
    field
      g₀ : S.P → S.F k B.m
      covers₀ : S.pull B.m g₀ (S.u k B.m) ≡ B.input
      g : Y → S.F k T.m
      pointed : g (S.baseP 1) ≡ S.f₀ k T.m
      covers : S.pull T.m g (S.u k T.m) ≡ T.input
      transfer : ∀ e → 0 < e → e < h + h
        → ((η : S.H (B.m + e) (S.F k B.m)) → S.pull (B.m + e) g₀ η ≡ W.zeroH (B.m + e))
        → (θ : S.H (T.m + e) (S.F k T.m)) → S.pull (T.m + e) g θ ≡ W.zeroH (T.m + e)
  n = T.m + h
  Small : Type
  Small = (l : ℕ) → A.pow2 l < h → S.act n (A.pow2 l) (A.Sq (A.pow2 l)) T.output ≡ W.zeroH (n + A.pow2 l)
  Nonzero : Type
  Nonzero = ¬ (S.act n h (A.Sq h) T.output ≡ W.zeroH (n + h))
