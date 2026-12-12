{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPageDifferentialLeaves where

-- Actual differential values of the precise atoms used by Phi.  The
-- due atom retains its original theta, family, page-index transport,
-- and specified outgoing column/row coordinate.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isProp×; isContr→isProp)
open import Cubical.Data.Nat using (ℕ; suc; predℕ; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_; ΣPathP)
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualWords as Words
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelPageRetainedLeaves as Retained
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelGridZeros as Zeros
import Hopf.StableRecognitionBorelTermPropagation as Propagation
import Hopf.StableRecognitionBorelWordTransgression as Word
import Hopf.StableRecognitionBorelMappedPositive as Mapped
import Hopf.StableRecognitionBorelDueFamilyDifferential as Due
import Hopf.StableRecognitionGridOutgoingInto as Outgoing

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module W = Words.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module Current = Evaluation.At m positive Q k (<-weaken pages)
    module U = Units.At m positive D
    module Z = Zeros.Over Integral.ℤRing
    module L = Propagation.Over Integral.ℤRing
    module R = Retained.At m positive Q k pages
    module Out = Outgoing.Over Integral.ℤRing

  unit : (total : 0 ≤ guard D)
    → fst (Window.down (P.Step.Concrete.actual-window k 0 0 pages total))
        (U.unit k (<-weaken pages))
      ≡ LeftModuleStr.0m (snd (Window.lower (P.Step.Concrete.actual-window k 0 0 pages total)))
  unit total = isContr→isProp (Z.outgoing-outside k (P.page k) 0 0 zero-<suc) _ _

  y : (a : A.Index) (total : suc (A.fiber-weight a) + 0 ≤ guard D)
    → fst (Window.down (P.Step.Concrete.actual-window k (suc (A.fiber-weight a)) 0 pages total))
        (Current.y-value a)
      ≡ LeftModuleStr.0m (snd (Window.lower
          (P.Step.Concrete.actual-window k (suc (A.fiber-weight a)) 0 pages total)))
  y a total = isContr→isProp
    (Z.outgoing-outside k (P.page k) (suc (A.fiber-weight a)) 0 zero-<suc) _ _

  retained-x : (a : A.Index) → suc k ≤ A.offset a → (total : A.fiber-weight a ≤ guard D)
    → fst (Window.down (P.Step.Concrete.actual-window k 0 (A.fiber-weight a) pages total))
        (Current.x-value a)
      ≡ LeftModuleStr.0m (snd (Window.lower
          (P.Step.Concrete.actual-window k 0 (A.fiber-weight a) pages total)))
  retained-x a active total =
    cong (fst (Window.down (P.Step.Concrete.actual-window k 0 (A.fiber-weight a) pages total)))
      (sym (L.Leaf.current (R.x-leaf a active total)))
    ∙ snd (L.Leaf.cycle (R.x-leaf a active total))

  module Critical (a : A.Index) (due : A.offset a ≡ k) (total : A.fiber-weight a ≤ guard D) where
    private
      w = A.fiber-weight a
      index = A.dyadic-index a
      target-bound = snd index
      module ActualWord = Word.At m positive (fst (fst index)) (snd (fst index)) D target-bound
      module F = Due.At w D ActualWord.degree-positive target-bound B (W.Factor.theta a)
      active : k ≤ A.offset a
      active = subst (k ≤_) (sym due) ≤-refl
      mapped-active : k ≤ predℕ w
      mapped-active = subst (k ≤_) (W.due-position a) active
      page-position : predℕ w ≡ k
      page-position = sym (W.due-position a) ∙ due

    row : 0 + suc k ≡ w
    row = cong suc (sym due) ∙ A.offset-weight a

    column : suc w ≡ 0 + suc (suc k)
    column = cong suc (sym row)

    output = Out.into k (P.page k) 0 w (suc w) 0 column row

    private
      Data : ℕ → Type
      Data r = (suc r ≤ guard D) × (r ≤ predℕ w) × (suc w ≡ suc (suc r)) × (suc r ≡ w)

      data-prop : (r : ℕ) → isProp (Data r)
      data-prop r = isProp× isProp≤ (isProp× isProp≤ (isProp× (isSetℕ _ _) (isSetℕ _ _)))

      Index : Type
      Index = Σ[ r ∈ ℕ ] Data r

      statement : Index → Type
      statement (r , ps , act , col , rw) =
        fst (Window.down (P.Step.Concrete.actual-window r 0 w ps total))
          (W.Factor.source-family a r act)
        ≡ fst (Out.into r (P.page r) 0 w (suc w) 0 col rw)
          (W.Factor.target-family a r act)

      old-pages : suc (predℕ w) ≤ guard D
      old-pages = subst (_≤ guard D) (sym (cong suc page-position)) pages

      before : Index
      before = predℕ w , old-pages , ≤-refl , Due.column w ActualWord.degree-positive , Due.row w ActualWord.degree-positive

      after : Index
      after = k , pages , mapped-active , column , row

      index-path : before ≡ after
      index-path = ΣPathP (page-position , isProp→PathP (λ i → data-prop (page-position i)) _ _)

      actual-family : statement after
      actual-family = transport (cong statement index-path) (F.value old-pages total)

    value : fst (Window.down (P.Step.Concrete.actual-window k 0 w pages total)) (Current.x-value a)
      ≡ fst output (Current.y-value a)
    value = cong (fst (Window.down (P.Step.Concrete.actual-window k 0 w pages total)))
        (Current.x-active a active)
      ∙ actual-family
      ∙ cong (fst output) (sym (Current.y-active a active))
