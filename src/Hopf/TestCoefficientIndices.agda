module Hopf.TestCoefficientIndices where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; doubleℕ; predℕ; +-zero; +-suc)
open import Cubical.Data.Nat.Order hiding (lt; eq)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
import Bott.Coh.K2 as K2
open import Hopf.Dimensions using (pow2; pow2-mono; pow2-positive; positive-pred)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.Algebra as A
import Hopf.Secondary as S
import Hopf.ActionLaws as W
import Hopf.TestCoefficientInputs as Inputs

private
  double-add : ∀ a b → doubleℕ (a + b) ≡ doubleℕ a + doubleℕ b
  double-add zero b = refl
  double-add (suc a) b = cong (2 +_) (double-add a b)
  pred-even : ∀ a b → 0 < a → predℕ ((a + a) + (b + b)) ≡ suc (doubleℕ (predℕ a + b))
  pred-even zero b pos = Empty.rec (¬-<-zero pos)
  pred-even (suc a) b pos = cong predℕ (cong₂ _+_ (sym (double-as-sum (suc a))) (sym (double-as-sum b)))
    ∙ cong suc (sym (double-add a b))
  odd-index : ∀ i j → 0 < i → 0 < j → Σ[ t ∈ ℕ ] (predℕ (pow2 i + pow2 j) ≡ suc (doubleℕ t))
  odd-index zero j pos _ = Empty.rec (¬-<-zero pos)
  odd-index (suc i) zero _ pos = Empty.rec (¬-<-zero pos)
  odd-index (suc i) (suc j) _ _ = _ , pred-even (pow2 i) (pow2 j) (pow2-positive i)

module At (k : ℕ) (high : 3 ≤ k) where
  open Inputs.At k high
  e : A.J k → ℕ
  e t = predℕ (A.weight t)
  up : ∀ t → suc (e t) ≡ A.weight t
  up t = positive-pred _ (≤-trans (pow2-positive (A.iOf t)) ≤SumLeft)
  positive : ∀ t → 0 < e t
  positive t = pred-≤-pred (subst (2 ≤_) (sym (up t)) (≤-+-≤ (pow2-positive (A.iOf t)) (pow2-positive (A.jOf t))))
  below : ∀ t → e t < h + h
  below t = subst (_≤ h + h) (sym (up t))
    (≤-+-≤ (pow2-mono (≤-trans (A.i≤j t) (A.j≤k t))) (pow2-mono (A.j≤k t)))
  low-degree : ∀ t → A.jOf t < k → e t < h
  low-degree t lt = subst (_≤ h) (sym (up t)) (≤-trans
    (≤-+-≤ (pow2-mono (A.i≤j t)) ≤-refl) (pow2-mono lt))

  module On (lifts : LiftPair) where
    open LiftPair lifts
    lower : LowValues → ∀ t → A.jOf t < k → (θ : S.H (T.m + e t) (S.F k T.m))
      → S.pull (T.m + e t) g θ ≡ W.zeroH (T.m + e t)
    lower low t lt = transfer (e t) (positive t) (below t) (low g₀ covers₀ (e t) (positive t) (low-degree t lt))

    -- In fact this works throughout the positive-index columns, not just the last row.
    positive-column : ∀ t → 0 < A.iOf t → (θ : S.H (T.m + e t) (S.F k T.m))
      → S.pull (T.m + e t) g θ ≡ W.zeroH (T.m + e t)
    positive-column t pos = transfer (e t) (positive t) (below t) (λ η → vanish (S.pull (B.m + e t) g₀ η))
      where
      w = odd-index (A.iOf t) (A.jOf t) pos (<≤-trans pos (A.i≤j t))
      b = w .fst
      q = h + b
      degree : B.m + e t ≡ suc (2 · q)
      degree = cong (B.m +_) (w .snd) ∙ +-suc B.m (doubleℕ b)
        ∙ cong suc (sym (double-add h b) ∙ double-as-sum q ∙ cong (q +_) (sym (+-zero q)))
      vanish : (a : S.H (B.m + e t) S.P) → a ≡ W.zeroH (B.m + e t)
      vanish = subst (λ n → (a : S.H n S.P) → a ≡ W.zeroH n) (sym degree) (K2.K2-odd ℤ/2CommRing q)
