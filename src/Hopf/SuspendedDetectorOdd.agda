{-# OPTIONS --lossy-unification #-}
module Hopf.SuspendedDetectorOdd where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _·_; doubleℕ; +-zero)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.SuspensionGap using (desuspend)
import Hopf.CriticalEvaluationCore as S
import Hopf.DetectorSpace as Detector

private
  step : ∀ s n → 1 ≤ n → Iso (S.H (suc n) (S.SuspP (suc s))) (S.H n (S.SuspP s))
  step s zero positive = Empty.rec (¬-<-zero positive)
  step s (suc n) positive = desuspend (S.SuspP s , S.baseP s) n

  desuspend-all : ∀ s n → 1 ≤ n → Iso (S.H (s + n) (S.SuspP s)) (S.H n S.P)
  desuspend-all zero n positive = idIso
  desuspend-all (suc s) n positive = compIso
    (step s (s + n) (≤-trans positive ≤SumRight)) (desuspend-all s n positive)

  twice : ∀ k → doubleℕ k ≡ 2 · k
  twice k = double-as-sum k ∙ cong (k +_) (sym (+-zero k))

opaque
  odd : ∀ s k → (x : S.H (s + suc (doubleℕ k)) (S.SuspP s))
    → x ≡ zeroH (s + suc (doubleℕ k))
  odd s k x = isoFunInjective e x (zeroH (s + suc (doubleℕ k)))
    (gone (Iso.fun e x) ∙ sym (gone (Iso.fun e (zeroH (s + suc (doubleℕ k))))))
    where
    e : Iso (S.H (s + suc (doubleℕ k)) (S.SuspP s)) (S.H (suc (doubleℕ k)) S.P)
    e = desuspend-all s (suc (doubleℕ k)) zero-<suc
    gone : (a : S.H (suc (doubleℕ k)) S.P) → a ≡ zeroH (suc (doubleℕ k))
    gone = subst (λ n → (a : S.H n S.P) → a ≡ zeroH n)
      (sym (cong suc (twice k))) (Detector.odd-zero k)

private
  inside : ∀ a b → (a + a) + ((suc b) + (suc b)) ≡ suc (suc ((a + a) + (b + b)))
  inside a b = solveℕ!

  arithmetic : ∀ s h a b
    → (s + (h + h)) + predℕ ((a + a) + ((suc b) + (suc b)))
      ≡ s + suc ((h + a + b) + (h + a + b))
  arithmetic s h a b = cong ((s + (h + h)) +_)
      (cong predℕ (inside a b))
    ∙ solveℕ!

  pair-grade : ∀ s h i l
    → (s + doubleℕ h) + predℕ (pow2 (suc i) + pow2 (suc l))
      ≡ s + suc (doubleℕ (h + pow2 i + predℕ (pow2 l)))
  pair-grade s h i l = cong (λ b → (s + doubleℕ h) + predℕ ((a + a) + (b + b)))
      (sym (positive-pred (pow2 l) (pow2-positive l)))
    ∙ cong (_+ predℕ ((a + a) + ((suc b) + (suc b)))) (cong (s +_) (double-as-sum h))
    ∙ arithmetic s h a b ∙ cong (λ n → s + suc n) (sym (double-as-sum (h + a + b)))
    where
    a = pow2 i
    b = predℕ (pow2 l)

-- Both positive primary indices contribute even weights, so the
-- corresponding secondary excess is odd after every suspension.
opaque
  positive-pair : ∀ s h i l
    → (x : S.H ((s + doubleℕ h) + predℕ (pow2 (suc i) + pow2 (suc l))) (S.SuspP s))
    → x ≡ zeroH ((s + doubleℕ h) + predℕ (pow2 (suc i) + pow2 (suc l)))
  positive-pair s h i l = subst
    (λ n → (x : S.H n (S.SuspP s)) → x ≡ zeroH n)
    (sym (pair-grade s h i l)) (odd s (h + pow2 i + predℕ (pow2 l)))
