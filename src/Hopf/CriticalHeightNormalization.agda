{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; predℕ; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (isProp¬)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
import Cubical.HITs.SetTruncation as ST
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono; positive-pred)
open import Hopf.LoopingAction using (Gr; tag)
open import Hopf.ActionLaws using (plusH; zeroH; pull-plus)
open import Hopf.SquareStability using (sqClass)
import Hopf.Algebra as A
import Hopf.RelationRows as Rows
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightCycle as Cycle
import Hopf.CriticalFullRelation as Full
import Hopf.CriticalRelationEvaluation as Evaluation
import Hopf.CriticalBarExtension as Extension
import Hopf.CriticalSuspendedLowValues as Suspended
import Hopf.LowValues as Low
import Hopf.FiberRestriction as F
import Hopf.BarLinearity as B
import Hopf.SecondaryUniqueness as Unique

private
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  cancel : ∀ {Y : Type} n (x y : S.H n Y) → plusH n x y ≡ zeroH n → y ≡ x
  cancel n x y p = sym (Coh.lUnitₕ n {G = ℤ/2} y)
    ∙ cong (λ z → plusH n z y) (sym (Coh.+ₕ≡id-ℤ/2 n x))
    ∙ sym (Coh.assocₕ n {G = ℤ/2} x x y)
    ∙ cong (plusH n x) p ∙ Coh.rUnitₕ n {G = ℤ/2} x

module At (j : ℕ) (large : 2 ≤ j) (complete : Rows.CompleteColon j) (low : Low.V (suc j)) where
  private
    module H = Height.At j large
    module C = Cycle.At j large A.normalizedCycles
    module Expand = Full.At A.normalizedCycles j
    expansion = Expand.expand complete C.difference
    module E = Evaluation.At j H.n H.stable (fst expansion)
    q = suc H.h₂
    N = H.n + H.h₂
    qlo : 2 ≤ q
    qlo = suc-≤-suc (pow2-positive (suc j))
    qhi : q ≤ pow2 (suc (suc j))
    qhi = ≤-+-≤ (pow2-positive (suc j)) ≤-refl
    drop = S.forget j (suc j) H.n ≤-sucℕ
    correction : S.H N (S.F (suc j) H.n)
    correction = S.pull N drop E.sum

    standard-restriction : S.restrict (suc j) H.n N H.standard ≡ B.barL (suc j) q H.n C.vector
    standard-restriction = S.L (suc j) q H.n C.standard qlo qhi H.stable .fst .snd

    chosen-restriction : S.restrict (suc j) H.n N H.chosen
      ≡ B.barL (suc j) q H.n (fst (A.z 0 (suc j) zero-≤ C.normalization-gap))
    chosen-restriction = F.restrict-φ 0 (suc j) H.n zero-≤ H.Next.gap H.stable
      ∙ cong (λ gap → B.barL (suc j) q H.n (fst (A.z 0 (suc j) zero-≤ gap)))
        (isProp¬ (suc j ≡ 1) H.Next.gap C.normalization-gap)

    correction-restriction : S.restrict j H.n N E.sum ≡ B.barL j q H.n (fst C.difference)
    correction-restriction = E.restriction ∙ cong (B.barL j q H.n) (snd expansion)

    difference-restriction : S.restrict (suc j) H.n N (plusH N H.standard H.chosen)
      ≡ S.restrict (suc j) H.n N correction
    difference-restriction = sym (pull-plus N (S.ell (suc j) H.n) H.standard H.chosen)
      ∙ cong₂ (plusH N) standard-restriction chosen-restriction
      ∙ sym (B.Linear.ev-plus (suc j) q H.n (B.loopClasses (suc j) H.n) C.vector
        (fst (A.z 0 (suc j) zero-≤ C.normalization-gap)))
      ∙ cong (B.barL (suc j) q H.n) (sym C.difference-extends)
      ∙ Extension.bar-extends j (suc j) q H.n ≤-sucℕ (fst C.difference)
      ∙ sym (cong (S.pull N (F.drop-loops j (suc j) H.n ≤-sucℕ)) correction-restriction)
      ∙ sym (F.restrict-forget j (suc j) H.n N ≤-sucℕ E.sum)

    difference-class : plusH N H.standard H.chosen ≡ correction
    difference-class = Unique.At.restriction-mono (suc j) H.n q qlo qhi H.stable
      (plusH N H.standard H.chosen) correction difference-restriction

    low-positive : (t : A.J j) → 0 < predℕ (A.weight t)
    low-positive t = pred-≤-pred (subst (2 ≤_)
      (sym (positive-pred (A.weight t) (≤-trans (pow2-positive (A.iOf t)) ≤SumLeft)))
      (≤-+-≤ (pow2-positive (A.iOf t)) (pow2-positive (A.jOf t))))

    low-bound : (t : A.J j) → predℕ (A.weight t) < H.h₂
    low-bound t = subst (_≤ H.h₂)
      (sym (positive-pred (A.weight t) (≤-trans (pow2-positive (A.iOf t)) ≤SumLeft)))
      (≤-+-≤ (pow2-mono (≤-trans (A.i≤j t) (A.j≤k t))) (pow2-mono (A.j≤k t)))

    -- Move only the graded input. This keeps the actual map T∘g and
    -- avoids pretending its source lift is a desuspension of a map.
    Over : Gr (S.SuspP H.t) → Type
    Over (d , v) = (g : S.SuspP H.t → S.F (suc j) d)
      → S.pull d g (S.u (suc j) d) ≡ v
      → (e : ℕ) → 0 < e → e < H.h₂
      → (η : S.H (d + e) (S.F (suc j) d)) → S.pull (d + e) g η ≡ zeroH (d + e)

    native-low : Over (tag (H.t + doubleℕ H.h₂) (S.σ H.t (doubleℕ H.h₂) (S.yPow H.h₂)))
    native-low = Suspended.At.all-suspensions (suc j) low H.t

  opaque
    normalization : Height.At.Normalization j large
    normalization D g covers = cancel N (S.pull N tg H.standard) (S.pull N tg H.chosen)
      (pull-plus N tg H.standard H.chosen ∙ cong (S.pull N tg) difference-class
        ∙ pull-comp N tg drop E.sum ∙ E.Test.vanishes test test-low)
      where
      tg : S.SuspP H.t → S.F (suc j) H.n
      tg x = fst (H.M.Chosen.T D) (g x)
      test : S.SuspP H.t → S.F j H.n
      test x = drop (tg x)
      input-path : tag H.n (S.pull H.n tg (S.u (suc j) H.n))
        ≡ tag (H.t + doubleℕ H.h₂) (S.σ H.t (doubleℕ H.h₂) (S.yPow H.h₂))
      input-path = cong (tag H.n) (cong (sqClass H.m H.h₂) covers) ∙ H.I.suspended-top H.t
      all-low : (e : ℕ) → 0 < e → e < H.h₂
        → (η : S.H (H.n + e) (S.F (suc j) H.n)) → S.pull (H.n + e) tg η ≡ zeroH (H.n + e)
      all-low = subst Over (sym input-path) native-low tg refl
      test-low : (t : A.J j) → S.pull (E.n t) test (E.intermediate t) ≡ zeroH (E.n t)
      test-low t = sym (pull-comp (E.n t) tg drop (E.intermediate t))
        ∙ all-low (predℕ (A.weight t)) (low-positive t) (low-bound t)
          (S.pull (E.n t) drop (E.intermediate t))
