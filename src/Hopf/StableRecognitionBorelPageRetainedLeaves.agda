{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPageRetainedLeaves where

-- Every still-active named atom has its ORIGINAL specified physical
-- cycle and next-page quotient.  The displayed values are exactly the
-- values used by PageEvaluation, including its decidable active test.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualWords as Words
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelTermPropagation as Propagation

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module W = Words.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module Current = Evaluation.At m positive Q k (<-weaken pages)
    module Next = Evaluation.At m positive Q (suc k) pages
    module L = Propagation.Over Integral.ℤRing
    module U = Units.At m positive D

    move-leaf : (p q : ℕ) (bound : p + q ≤ guard D)
      {old-pages : suc k ≤ guard D} {old-bound : p + q ≤ guard D}
      {now : fst (P.page k p q)} {later : fst (P.page (suc k) p q)}
      → L.Leaf (P.Step.Concrete.actual-window k p q old-pages old-bound)
          (P.page (suc k) p q) (P.Step.next-page-coordinates k p q old-pages old-bound) now later
      → L.Leaf (P.Step.Concrete.actual-window k p q pages bound)
          (P.page (suc k) p q) (P.Step.next-page-coordinates k p q pages bound) now later
    move-leaf p q bound {old-pages} {old-bound} {now} {later} = subst2
      (λ ps total → L.Leaf (P.Step.Concrete.actual-window k p q ps total)
        (P.page (suc k) p q) (P.Step.next-page-coordinates k p q ps total) now later)
      (isProp≤ old-pages pages) (isProp≤ old-bound bound)

    unit-raw : L.Leaf (U.Step.Actual.Concrete.actual-window k pages) (P.page (suc k) 0 0)
      (U.Step.Actual.next-page-coordinates k pages)
      (U.unit k (<-weaken pages)) (U.unit (suc k) pages)
    unit-raw .L.Leaf.cycle = U.Step.cycle k pages
    unit-raw .L.Leaf.current = refl
    unit-raw .L.Leaf.next = U.Step.next k pages

  unit-leaf : (bound : 0 ≤ guard D)
    → L.Leaf (P.Step.Concrete.actual-window k 0 0 pages bound) (P.page (suc k) 0 0)
      (P.Step.next-page-coordinates k 0 0 pages bound)
      (U.unit k (<-weaken pages)) (U.unit (suc k) pages)
  unit-leaf bound = move-leaf 0 0 bound unit-raw

  private
    module X (a : A.Index) (active : suc k ≤ A.offset a) where
      before = subst (suc k ≤_) (W.due-position a) active
      module S = W.Factor.Survival.Source a k before

      raw : L.Leaf S.Step.Concrete.actual-window (P.page (suc k) 0 (A.fiber-weight a))
        S.Step.next-page-coordinates (Current.x-value a) (Next.x-value a)
      raw .L.Leaf.cycle = S.cycle
      raw .L.Leaf.current = S.value
        ∙ cong (W.Factor.source-family a k) (isProp≤ _ _)
        ∙ sym (Current.x-active a (<-weaken active))
      raw .L.Leaf.next = Next.x-active a active
        ∙ cong (W.Factor.source-family a (suc k)) (isProp≤ _ _)
        ∙ S.next

    module Y (a : A.Index) (active : suc k ≤ A.offset a) where
      before = subst (suc k ≤_) (W.due-position a) active
      module S = W.Factor.Survival.Target a k before

      raw : L.Leaf S.Step.Concrete.actual-window (P.page (suc k) (suc (A.fiber-weight a)) 0)
        S.Step.next-page-coordinates (Current.y-value a) (Next.y-value a)
      raw .L.Leaf.cycle = S.cycle
      raw .L.Leaf.current = S.value
        ∙ cong (W.Factor.target-family a k) (isProp≤ _ _)
        ∙ sym (Current.y-active a (<-weaken active))
      raw .L.Leaf.next = Next.y-active a active
        ∙ cong (W.Factor.target-family a (suc k)) (isProp≤ _ _)
        ∙ S.next

  x-leaf : (a : A.Index) → suc k ≤ A.offset a → (bound : A.fiber-weight a ≤ guard D)
    → L.Leaf (P.Step.Concrete.actual-window k 0 (A.fiber-weight a) pages bound)
      (P.page (suc k) 0 (A.fiber-weight a))
      (P.Step.next-page-coordinates k 0 (A.fiber-weight a) pages bound)
      (Current.x-value a) (Next.x-value a)
  x-leaf a active bound = move-leaf 0 (A.fiber-weight a) bound (X.raw a active)

  y-leaf : (a : A.Index) → suc k ≤ A.offset a → (bound : suc (A.fiber-weight a) + 0 ≤ guard D)
    → L.Leaf (P.Step.Concrete.actual-window k (suc (A.fiber-weight a)) 0 pages bound)
      (P.page (suc k) (suc (A.fiber-weight a)) 0)
      (P.Step.next-page-coordinates k (suc (A.fiber-weight a)) 0 pages bound)
      (Current.y-value a) (Next.y-value a)
  y-leaf a active bound = move-leaf (suc (A.fiber-weight a)) 0 bound (Y.raw a active)
