{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalHeightComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Data.Nat using (ℕ; suc; predℕ; _+_; +-assoc)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
open import Hopf.AdemPresentation using (Op; Sq)
open import Hopf.ActionLaws using (plusH; zeroH; zero-cast; pull-plus; act-pull; act-zero)
open import Hopf.Dimensions using (pow2-positive; positive-pred)
open import Hopf.LoopingAction using (Gr; tag; tag-cast; untag; down)
open import Hopf.CriticalLoopBoundary using (include)
open import Hopf.RelationRows using (Colon)
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightEvaluation as Evaluation
import Hopf.CriticalHeightAlgebra as Algebra
import Hopf.CriticalHeightAmbiguity as Ambiguity
import Hopf.CriticalHeightRestriction as Restriction
import Hopf.CriticalHeightOldRestriction as OldRestriction
import Hopf.CriticalHeightPrefixValue as PrefixValue
import Hopf.CriticalHeightLowTerms as LowTerms
import Hopf.LowValues as Low

private
  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

module At (j : ℕ) (large : 2 ≤ j) (col : Colon (suc j))
  (low : Low.V j) (next-low : Low.V (suc j)) where
  module H = Height.At j large
  module M = H.M
  module E = Evaluation.At j large
  module C = Algebra.At j large A.normalizedCycles
  module Expand = C.Expansion col
  module Values = PrefixValue.At j large Expand.coefficients low next-low
  module P = Values.P
  module Restr = Restriction.At j large
  open H using (m; n; h; h₂; t)
  N = n + h₂
  X = typ M.ExtendedFiber
  Y = S.SuspP t
  grade : P.N ≡ N
  grade = +-assoc m h₂ h₂

  oldClass : S.H N X
  oldClass = subst (λ d → S.H d X) grade (S.pull P.N E.drop P.sum)

  module Chosen (D : M.Diagram.Diagram) where
    module R = Restr.Chosen D
    private
      pre : Gr X → Gr (M.Column .snd ≡ M.Column .snd)
      pre (d , x) = tag d (S.pull d (include M.primary) x)

    opaque
      old-restriction : tag N (S.pull N (include M.primary) oldClass)
        ≡ down M.Column (tag (m + C.q) (M.eval (C.M.old C.oldPart)))
      old-restriction = cong pre (tag-cast grade (S.pull P.N E.drop P.sum))
        ∙ OldRestriction.At.restriction j large (h₂ + h₂) C.oldPart P.sum
          (P.restriction C.oldPart Expand.expands)

    opaque
      same-restriction : S.pull N (include M.primary) R.η ≡ S.pull N (include M.primary) oldClass
      same-restriction = untag N (R.old-restriction ∙ sym old-restriction)

  module Along (D : M.Diagram.Diagram) (g : Y → X)
    (covers : S.pull m g H.S.Lift.u ≡ H.S.input) where
    module Cmp = Chosen D
    module R = Cmp.R
    module L = LowTerms.At.Along j large low next-low D g covers
    module V = Values.Along D g covers
    private
      pre : Gr X → Gr Y
      pre (d , x) = tag d (S.pull d g x)

      h-below : h < h₂
      h-below = ≤-+-≤ (pow2-positive j) ≤-refl
      pred-positive : 0 < predℕ h₂
      pred-positive = pred-≤-pred (subst (2 ≤_)
        (sym (positive-pred h₂ (pow2-positive (suc j))))
        (≤-+-≤ (pow2-positive j) (pow2-positive j)))
      pred-below : predℕ h₂ < h₂
      pred-below = subst (_≤ h₂) (sym (positive-pred h₂ (pow2-positive (suc j)))) ≤-refl

      old₀-zero : S.pull (n + h) g R.old₀ ≡ zeroH (n + h)
      old₀-zero = pull-comp (n + h) g R.T Restr.input₀
        ∙ L.next-vanishes h (pow2-positive j) h-below Restr.input₀
      oldd-zero : S.pull (n + predℕ h₂) g R.oldd ≡ zeroH (n + predℕ h₂)
      oldd-zero = pull-comp (n + predℕ h₂) g R.T Restr.inputd
        ∙ L.next-vanishes (predℕ h₂) pred-positive pred-below Restr.inputd

      applied-zero : ∀ r d (p : r + d ≡ N) (a : Op d) (x : S.H r X)
        → S.pull r g x ≡ zeroH r
        → S.pull N g (subst (λ n → S.H n X) p (S.act r d a x)) ≡ zeroH N
      applied-zero r d p a x killed = sym (substCommSlice (λ n → S.H n X) (λ n → S.H n Y)
          (λ n → S.pull n g) p (S.act r d a x))
        ∙ cong (subst (λ n → S.H n Y) p)
          (sym (act-pull r d a g x) ∙ cong (S.act r d a) killed ∙ act-zero r d a)
        ∙ zero-cast p

    opaque
      correction-vanishes : S.pull N g R.η ≡ S.pull N g R.standard
      correction-vanishes = sym (pull-plus N g (plusH N R.standard R.middle) R.last)
        ∙ cong₂ (plusH N)
          (sym (pull-plus N g R.standard R.middle)
            ∙ cong (plusH N (S.pull N g R.standard))
              (applied-zero (n + h) h Restr.middle-degree (Sq h) R.old₀ old₀-zero)
            ∙ Coh.rUnitₕ N {G = ℤ/2} (S.pull N g R.standard))
          (applied-zero (n + predℕ h₂) 1 Restr.last-degree (Sq 1) R.oldd oldd-zero)
        ∙ Coh.rUnitₕ N {G = ℤ/2} (S.pull N g R.standard)

    opaque
      reduced : tag N (S.pull N (λ y → R.T (g y)) H.standard)
        ≡ E.run Expand.Gamma (tag (m + h) (S.pull (m + h) L.oldMap Values.Old.operation))
      reduced = cong (tag N) (sym (pull-comp N g R.T H.standard) ∙ sym correction-vanishes
          ∙ Ambiguity.At.Along.same-value j large g covers R.η oldClass Cmp.same-restriction)
        ∙ cong pre (tag-cast grade (S.pull P.N E.drop P.sum))
        ∙ cong (tag P.N) (pull-comp P.N g E.drop P.sum)
        ∙ V.value

  comparison : E.ReducedComparison Expand.Gamma
  comparison D g covers = Along.reduced D g covers
