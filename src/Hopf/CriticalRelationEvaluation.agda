{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalRelationEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; suc; _+_; predℕ; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
open import Hopf.ActionLaws using (plusH; zeroH; zero-plus; zero-cast; act-zero; pull-plus; act-pull)
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.FiberRestriction as F
import Hopf.BarLinearity as B
import Hopf.FiniteSum as Finite

private
  align : ∀ M b v d → b + suc v ≡ suc d → (M + v) + b ≡ M + d
  align M b v d path = sym (+-assoc M v b) ∙ cong (M +_)
    (+-comm v b ∙ cong predℕ (sym (+-suc b v) ∙ path))

-- Interpret an arbitrary homogeneous G expansion as an actual sum of
-- secondary classes followed by primary operations. It is independent
-- of theorem B's chosen coefficients and of the critical C evaluation.
module At (k m : ℕ) (stable : A.total k ≤ m) (a : A.Coefficients k) where
  X = S.F k m
  Ω = S.ΩB k m
  q = A.total k
  N = m + predℕ q
  n : A.J k → ℕ
  n t = m + predℕ (A.weight t)

  private
    module Ev = B.Evaluate k q m (B.loopClasses k m)
    module Lin = B.Linear k q m (B.loopClasses k m)
    bound : ∀ t → A.weight t ≤ m
    bound t = ≤-trans (A.bDegree k t , A.balance k t) stable

  grade : ∀ t → n t + A.bDegree k t ≡ N
  grade t = align m (A.bDegree k t) (predℕ (A.weight t)) (pow2 (suc k))
    (cong (A.bDegree k t +_)
      (positive-pred _ (≤-trans (pow2-positive (A.iOf t)) ≤SumLeft)) ∙ A.balance k t)

  intermediate : (t : A.J k) → S.H (n t) X
  intermediate t = S.pull (n t) (S.forget (A.jOf t) k m (A.j≤k t))
    (S.φ (A.iOf t) (A.jOf t) m (A.i≤j t) (A.gap t) (bound t))

  term : A.J k → S.H N X
  term t = subst (λ d → S.H d X) (grade t)
    (S.act (n t) (A.bDegree k t) (a t) (intermediate t))

  sum : S.H N X
  sum = A.foldJ k (zeroH N) (plusH N) term

  private
    polynomial : (t : A.J k) → S.H (n t) Ω
    polynomial t = B.Scale.polynomial k m (B.loopClasses k m) A.normalizedCycles a t

    restrict-input : ∀ t → S.restrict k m (n t) (intermediate t) ≡ polynomial t
    restrict-input t = F.restrict-forget-φ (A.iOf t) (A.jOf t) k m
        (A.i≤j t) (A.j≤k t) (A.gap t) (bound t)
      ∙ F.pull-barL (A.jOf t) k (A.weight t) m (A.j≤k t)
          (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t) .fst)

    restrict-term : ∀ t → S.restrict k m N (term t) ≡ Ev.ev (A.scaled A.normalizedCycles a t)
    restrict-term t = sym (substCommSlice (λ d → S.H d X) (λ d → S.H d Ω)
        (S.restrict k m) (grade t) (S.act (n t) (A.bDegree k t) (a t) (intermediate t)))
      ∙ cong (subst (λ d → S.H d Ω) (grade t))
        (sym (act-pull (n t) (A.bDegree k t) (a t) (S.ell k m) (intermediate t))
          ∙ cong (S.act (n t) (A.bDegree k t) (a t)) (restrict-input t))
      ∙ sym (B.Scale.At.scales k m (B.loopClasses k m) A.normalizedCycles a t (grade t))

    vector-sum : A.foldJ k (A.zeroL {k} {q}) B.plusL (A.scaled A.normalizedCycles a)
      ≡ A.relationSum A.normalizedCycles a
    vector-sum i l h d p = F.FoldMap.pairs (λ (v : A.L k q) → v l h d p)
      B.plusL A._+A_ (λ _ _ → refl) k (A.zeroL {k} {q}) A.zeroOp
      (A.scaled A.normalizedCycles a) (λ t → A.scaled A.normalizedCycles a t l h d p)
      refl (λ _ → refl) i

    evaluated-sum : A.foldJ k (zeroH N) (plusH N)
        (λ t → Ev.ev (A.scaled A.normalizedCycles a t))
      ≡ Ev.ev (A.relationSum A.normalizedCycles a)
    evaluated-sum = sym (F.FoldMap.pairs Ev.ev B.plusL (plusH N) Lin.ev-plus k
        (A.zeroL {k} {q}) (zeroH N) (A.scaled A.normalizedCycles a)
        (λ t → Ev.ev (A.scaled A.normalizedCycles a t)) Lin.ev-zero (λ _ → refl))
      ∙ cong Ev.ev vector-sum

  opaque
    restriction : S.restrict k m N sum ≡ B.barL k q m (A.relationSum A.normalizedCycles a)
    restriction = F.FoldMap.pairs (S.restrict k m N)
        (plusH N) (plusH N) (λ x y → sym (pull-plus N (S.ell k m) x y)) k
        (zeroH N) (zeroH N) term (λ t → Ev.ev (A.scaled A.normalizedCycles a t)) refl restrict-term
      ∙ evaluated-sum

  module Test {Y : Type} (g : Y → X)
    (low : (t : A.J k) → S.pull (n t) g (intermediate t) ≡ zeroH (n t)) where
    private
      term-zero : ∀ t → S.pull N g (term t) ≡ zeroH N
      term-zero t = sym (substCommSlice (λ d → S.H d X) (λ d → S.H d Y)
          (λ d → S.pull d g) (grade t) (S.act (n t) (A.bDegree k t) (a t) (intermediate t)))
        ∙ cong (subst (λ d → S.H d Y) (grade t))
          (sym (act-pull (n t) (A.bDegree k t) (a t) g (intermediate t))
            ∙ cong (S.act (n t) (A.bDegree k t) (a t)) (low t)
            ∙ act-zero (n t) (A.bDegree k t) (a t))
        ∙ zero-cast (grade t)

    opaque
      vanishes : S.pull N g sum ≡ zeroH N
      vanishes = Finite.foldJ-closed (λ η → S.pull N g η ≡ zeroH N)
        (zeroH N) (plusH N) refl
        (λ x y px py → sym (pull-plus N g x y) ∙ cong₂ (plusH N) px py ∙ zero-plus N)
        k term term-zero
