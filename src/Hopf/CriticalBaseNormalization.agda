{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalBaseNormalization where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; +-assoc; +-comm; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Coh
import Cubical.HITs.SetTruncation as ST
import Cubical.Data.Empty
open import Hopf.Dimensions using (pow2; pow2-positive; positive-pred)
import Hopf.Algebra as A
open import Hopf.ActionLaws using (plusH; zeroH; zero-plus; zero-cast; act-zero; pull-plus; act-pull)
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalBaseDetection as Base
import Hopf.CriticalBaseCycle as Cycle
import Hopf.CriticalBaseDifference as Difference
import Hopf.CriticalBarExtension as Extension
import Hopf.RelationGenerationCore as G
import Hopf.FiberRestriction as F
import Hopf.BarLinearity as B
import Hopf.SecondaryUniqueness as Unique
import Hopf.LiftIndependenceSuspension as Susp

private
  module D = Difference.At A.normalizedCycles Base.Target.gap
  a : A.Coefficients 1
  a = fst D.relation
  X = S.F 1 18
  Ω = S.ΩB 1 18
  module Ev = B.Evaluate 1 5 18 (B.loopClasses 1 18)
  module Lin = B.Linear 1 5 18 (B.loopClasses 1 18)

  align : ∀ M b v d → b + suc v ≡ suc d → (M + v) + b ≡ M + d
  align M b v d path = sym (+-assoc M v b) ∙ cong (M +_)
    (+-comm v b ∙ cong predℕ (sym (+-suc b v) ∙ path))

  n : A.J 1 → ℕ
  n t = 18 + predℕ (A.weight t)
  stable : ∀ t → A.weight t ≤ 18
  stable t = ≤-trans (A.bDegree 1 t , A.balance 1 t) (13 , refl)
  grade : ∀ t → n t + A.bDegree 1 t ≡ 22
  grade t = align 18 (A.bDegree 1 t) (predℕ (A.weight t)) 4
    (cong (A.bDegree 1 t +_)
      (positive-pred _ (≤-trans (pow2-positive (A.iOf t)) ≤SumLeft)) ∙ A.balance 1 t)

  intermediate : (t : A.J 1) → S.H (n t) X
  intermediate t = S.pull (n t) (S.forget (A.jOf t) 1 18 (A.j≤k t))
    (S.φ (A.iOf t) (A.jOf t) 18 (A.i≤j t) (A.gap t) (stable t))

  term : A.J 1 → S.H 22 X
  term t = subst (λ d → S.H d X) (grade t)
    (S.act (n t) (A.bDegree 1 t) (a t) (intermediate t))

  correction : S.H 22 X
  correction = A.foldJ 1 (zeroH 22) (plusH 22) term

  polynomial : (t : A.J 1) → S.H (n t) Ω
  polynomial t = B.Scale.polynomial 1 18 (B.loopClasses 1 18) A.normalizedCycles a t

  restrict-input : ∀ t → S.restrict 1 18 (n t) (intermediate t) ≡ polynomial t
  restrict-input t = F.restrict-forget-φ (A.iOf t) (A.jOf t) 1 18
      (A.i≤j t) (A.j≤k t) (A.gap t) (stable t)
    ∙ F.pull-barL (A.jOf t) 1 (A.weight t) 18 (A.j≤k t)
        (A.z (A.iOf t) (A.jOf t) (A.i≤j t) (A.gap t) .fst)

  restrict-term : ∀ t → S.restrict 1 18 22 (term t) ≡ Ev.ev (A.scaled A.normalizedCycles a t)
  restrict-term t = sym (substCommSlice (λ d → S.H d X) (λ d → S.H d Ω)
      (S.restrict 1 18) (grade t) (S.act (n t) (A.bDegree 1 t) (a t) (intermediate t)))
    ∙ cong (subst (λ d → S.H d Ω) (grade t))
      (sym (act-pull (n t) (A.bDegree 1 t) (a t) (S.ell 1 18) (intermediate t))
        ∙ cong (S.act (n t) (A.bDegree 1 t) (a t)) (restrict-input t))
    ∙ sym (B.Scale.At.scales 1 18 (B.loopClasses 1 18) A.normalizedCycles a t (grade t))

  vector-sum : A.foldJ 1 (A.zeroL {1} {5}) B.plusL (A.scaled A.normalizedCycles a)
    ≡ A.relationSum A.normalizedCycles a
  vector-sum i l h d p = F.FoldMap.pairs (λ (v : A.L 1 5) → v l h d p)
    B.plusL A._+A_ (λ _ _ → refl) 1 (A.zeroL {1} {5}) A.zeroOp
    (A.scaled A.normalizedCycles a) (λ t → A.scaled A.normalizedCycles a t l h d p)
    refl (λ _ → refl) i

  evaluated-sum : A.foldJ 1 (zeroH 22) (plusH 22)
      (λ t → Ev.ev (A.scaled A.normalizedCycles a t))
    ≡ Ev.ev (A.relationSum A.normalizedCycles a)
  evaluated-sum = sym (F.FoldMap.pairs Ev.ev B.plusL (plusH 22) Lin.ev-plus 1
      (A.zeroL {1} {5}) (zeroH 22) (A.scaled A.normalizedCycles a)
      (λ t → Ev.ev (A.scaled A.normalizedCycles a t)) Lin.ev-zero (λ _ → refl))
    ∙ cong Ev.ev vector-sum

  correction-restriction : S.restrict 1 18 22 correction ≡ B.barL 1 5 18 (fst D.difference)
  correction-restriction = F.FoldMap.pairs (S.restrict 1 18 22)
      (plusH 22) (plusH 22) (λ x y → sym (pull-plus 22 (S.ell 1 18) x y)) 1
      (zeroH 22) (zeroH 22) term (λ t → Ev.ev (A.scaled A.normalizedCycles a t)) refl restrict-term
    ∙ evaluated-sum ∙ cong Ev.ev (snd D.relation)

  upper-correction : S.H 22 (S.F 2 18)
  upper-correction = S.pull 22 (S.forget 1 2 18 ≤-sucℕ) correction

  chosen-restriction : S.restrict 2 18 22 Base.Target.operation
    ≡ B.barL 2 5 18 (fst (A.z 0 2 zero-≤ Base.Target.gap))
  chosen-restriction = F.restrict-φ 0 2 18 zero-≤ Base.Target.gap Base.Target.stable

  standard-restriction : S.restrict 2 18 22 Base.standard ≡ B.barL 2 5 18 Cycle.vector
  standard-restriction = S.L 2 5 18 Cycle.standard (3 , refl) (3 , refl) (13 , refl) .fst .snd

  difference-restriction : S.restrict 2 18 22 (plusH 22 Base.standard Base.Target.operation)
    ≡ S.restrict 2 18 22 upper-correction
  difference-restriction = sym (pull-plus 22 (S.ell 2 18) Base.standard Base.Target.operation)
    ∙ cong₂ (plusH 22) standard-restriction chosen-restriction
    ∙ sym (B.Linear.ev-plus 2 5 18 (B.loopClasses 2 18) Cycle.vector
      (fst (A.z 0 2 zero-≤ Base.Target.gap)))
    ∙ cong (B.barL 2 5 18) (sym D.difference-extends)
    ∙ Extension.bar-extends 1 2 5 18 ≤-sucℕ (fst D.difference)
    ∙ sym (cong (S.pull 22 (F.drop-loops 1 2 18 ≤-sucℕ)) correction-restriction)
    ∙ sym (F.restrict-forget 1 2 18 22 ≤-sucℕ correction)

  difference-class : plusH 22 Base.standard Base.Target.operation ≡ upper-correction
  difference-class = Unique.At.restriction-mono 2 18 5 (3 , refl) (3 , refl) (13 , refl)
    (plusH 22 Base.standard Base.Target.operation) upper-correction difference-restriction

  module Odd = Susp.Polynomial 2 10 4 (3 , refl)

  -- J₁ has just the two diagonal pairs (0,0) and (1,1), of odd
  -- secondary output degree 19 and 21. Their values vanish on Σ¹⁰P.
  input-zero : (g : S.SuspP 10 → X) → (t : A.J 1)
    → S.pull (n t) g (intermediate t) ≡ zeroH (n t)
  input-zero g (A.pairJ zero zero ij jk gap) = Odd.odd-vanishes 0 zero-<suc _
  input-zero g (A.pairJ zero (suc zero) ij jk gap) = Cubical.Data.Empty.rec (gap refl)
  input-zero g (A.pairJ (suc zero) (suc zero) ij jk gap) = Odd.odd-vanishes 1 ≤-refl _
  input-zero g (A.pairJ (suc i) zero ij jk gap) = Cubical.Data.Empty.rec (¬-<-zero ij)
  input-zero g (A.pairJ (suc (suc i)) (suc zero) ij jk gap) = Cubical.Data.Empty.rec
    (¬-<-zero (pred-≤-pred ij))
  input-zero g (A.pairJ i (suc (suc j)) ij jk gap) = Cubical.Data.Empty.rec
    (¬-<-zero (pred-≤-pred jk))

  term-zero : (g : S.SuspP 10 → X) → ∀ t → S.pull 22 g (term t) ≡ zeroH 22
  term-zero g t = sym (substCommSlice (λ d → S.H d X) (λ d → S.H d (S.SuspP 10))
      (λ d → S.pull d g) (grade t) (S.act (n t) (A.bDegree 1 t) (a t) (intermediate t)))
    ∙ cong (subst (λ d → S.H d (S.SuspP 10)) (grade t))
      (sym (act-pull (n t) (A.bDegree 1 t) (a t) g (intermediate t))
        ∙ cong (S.act (n t) (A.bDegree 1 t) (a t)) (input-zero g t)
        ∙ act-zero (n t) (A.bDegree 1 t) (a t))
    ∙ zero-cast (grade t)

  correction-zero : (g : S.SuspP 10 → X) → S.pull 22 g correction ≡ zeroH 22
  correction-zero g = F.FoldMap.pairs (S.pull 22 g) (plusH 22) (plusH 22)
      (λ x y → sym (pull-plus 22 g x y)) 1 (zeroH 22) (zeroH 22) term (λ _ → zeroH 22)
      refl (term-zero g)
    ∙ cong₂ (plusH 22) refl (zero-plus 22) ∙ zero-plus 22

  pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
  pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  cancel : ∀ {Y : Type} (x y : S.H 22 Y) → plusH 22 x y ≡ zeroH 22 → y ≡ x
  cancel x y p = sym (Coh.lUnitₕ 22 {G = ℤ/2} y)
    ∙ cong (λ z → plusH 22 z y) (sym (Coh.+ₕ≡id-ℤ/2 22 x))
    ∙ sym (Coh.assocₕ 22 {G = ℤ/2} x x y)
    ∙ cong (plusH 22 x) p ∙ Coh.rUnitₕ 22 {G = ℤ/2} x

opaque
  normalization : Base.Normalization
  normalization g covers = cancel (S.pull 22 g Base.standard) (S.pull 22 g Base.Target.operation)
    (pull-plus 22 g Base.standard Base.Target.operation
      ∙ cong (S.pull 22 g) difference-class
      ∙ pull-comp 22 g (S.forget 1 2 18 ≤-sucℕ) correction
      ∙ correction-zero (λ x → S.forget 1 2 18 ≤-sucℕ (g x)))
