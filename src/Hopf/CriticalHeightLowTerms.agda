{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightLowTerms where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.LoopingAction using (Gr; tag)
open import Hopf.SquareStability using (sqClass)
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightEvaluation as Evaluation
import Hopf.CriticalSuspendedLowValues as Suspended
import Hopf.SuspendedDetectorOdd as Odd
import Hopf.LowValues as Low

private
  pow2-strict : ∀ {l j} → l < j → pow2 l < pow2 j
  pow2-strict {l} below = <≤-trans (≤-+-≤ (pow2-positive l) ≤-refl) (pow2-mono below)

module At (j : ℕ) (large : 2 ≤ j) (low : Low.V j) (next-low : Low.V (suc j)) where
  module H = Height.At j large
  module E = Evaluation.At j large
  module M = H.M
  open H using (m; n; h; h₂; t)
  X = S.SuspP t

  module Along (D : M.Diagram.Diagram) (g : X → typ M.ExtendedFiber)
    (covers : S.pull m g H.S.Lift.u ≡ H.S.input) where
    oldMap : X → S.F j m
    oldMap x = E.drop (g x)
    nextMap : X → S.F (suc j) n
    nextMap x = fst (M.Chosen.T D) (g x)

    -- Every old row except (0,j) dies: zero-index rows lie below h,
    -- and rows with two positive indices have odd reduced degree.
    opaque
      old-vanishes : (u : A.J j) → ¬ ((A.iOf u ≡ 0) × (A.jOf u ≡ j))
        → (η : S.H (m + predℕ (A.weight u)) (S.F j m))
        → S.pull (m + predℕ (A.weight u)) oldMap η ≡ zeroH (m + predℕ (A.weight u))
      old-vanishes (A.pairJ zero l il lj gap) apart η = Suspended.At.all-suspensions j low t oldMap covers
        (pow2 l) (pow2-positive l) (pow2-strict (≤→< lj (λ p → apart (refl , p)))) η
      old-vanishes (A.pairJ (suc i) zero il lj gap) apart η = Empty.rec (¬-<-zero il)
      old-vanishes (A.pairJ (suc i) (suc l) il lj gap) apart η = Odd.positive-pair t h i l
        (S.pull (m + predℕ (pow2 (suc i) + pow2 (suc l))) oldMap η)

    private
      Over : Gr X → Type
      Over (d , v) = (f : X → S.F (suc j) d)
        → S.pull d f (S.u (suc j) d) ≡ v
        → (e : ℕ) → 0 < e → e < h₂
        → (η : S.H (d + e) (S.F (suc j) d)) → S.pull (d + e) f η ≡ zeroH (d + e)

      native-low : Over (tag (t + doubleℕ h₂) (S.σ t (doubleℕ h₂) (S.yPow h₂)))
      native-low = Suspended.At.all-suspensions (suc j) next-low t

      input-path : tag n (S.pull n nextMap (S.u (suc j) n))
        ≡ tag (t + doubleℕ h₂) (S.σ t (doubleℕ h₂) (S.yPow h₂))
      input-path = cong (tag n) (cong (sqClass m h₂) covers) ∙ H.I.suspended-top t

    opaque
      next-vanishes : (e : ℕ) → 0 < e → e < h₂
        → (η : S.H (n + e) (S.F (suc j) n)) → S.pull (n + e) nextMap η ≡ zeroH (n + e)
      next-vanishes = subst Over (sym input-path) native-low nextMap refl
