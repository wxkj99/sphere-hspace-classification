module Hopf.CriticalPropagation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; invIso; isoFunInjective)
open import Cubical.Foundations.Transport using (pathToIso)
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ; _+_; _·_; +-zero; predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Fin.Properties using (Iso-Bool-Fin2)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.CriticalEvaluationCore
open import Hopf.CriticalEvaluationFiber using (LoopMap)
import Hopf.CriticalEvaluation as Eval
import Hopf.CriticalLoopMap as Maps
import Hopf.CriticalLoopBar as Bars
import Hopf.LiftIndependenceSuspension as Indep
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.Algebra using (z)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.DetectorPowers using (powers-nonzero)
import Hopf.DetectorSpace as D

private
  unique-true : (z a b : Bool) → ¬ (a ≡ z) → ¬ (b ≡ z) → a ≡ b
  unique-true false false _ na _ = Empty.rec (na refl)
  unique-true false true false _ nb = Empty.rec (nb refl)
  unique-true false true true _ _ = refl
  unique-true true true _ na _ = Empty.rec (na refl)
  unique-true true false true _ nb = Empty.rec (nb refl)
  unique-true true false false _ _ = refl

  -- In the even cohomology of K(ℤ,2), a nonzero value already fixes
  -- the coefficient of the concrete polynomial generator.
  nonzero-power : ∀ t d (p : doubleℕ t ≡ d) (a : H d P) → ¬ (a ≡ zeroH d)
    → a ≡ subst (λ n → H n P) p (yPow t)
  nonzero-power t d path = J (λ d p → (a : H d P) → ¬ (a ≡ zeroH d)
    → a ≡ subst (λ n → H n P) p (yPow t)) at-base path
    where
    n = doubleℕ t
    e : n ≡ 2 · t
    e = double-as-sum t ∙ cong (t +_) (sym (+-zero t))
    bits : Iso (H n P) Bool
    bits = compIso (pathToIso (cong (λ d → H d P) e))
      (compIso (invIso (equivToIso (D.E.evenEquiv t .fst))) (invIso Iso-Bool-Fin2))
    f = Iso.fun bits
    at-base : (a : H n P) → ¬ (a ≡ zeroH n) → a ≡ subst (λ n → H n P) (refl {x = n}) (yPow t)
    at-base a nz = isoFunInjective bits a (yPow t)
      (unique-true (f (zeroH n)) (f a) (f (yPow t)) (λ p → nz (isoFunInjective bits _ _ p))
        (λ p → powers-nonzero t (isoFunInjective bits _ _ p)))
      ∙ sym (substRefl {B = λ n → H n P} {x = n} (yPow t))

module At (j : ℕ) (b : 2 ≤ j) where
  private
    module T t = Critical j t b
    module V t = Eval.Level j t b
    h = pow2 j
    pos = pow2-positive j
    short : h < pow2 (suc j)
    short = ≤-+-≤ pos (≤-refl {m = h})
    cycle = z 0 j zero-≤ (T.gap 0)

  independent : ∀ t → V.Independence t
  independent t ((g , _) , p) ((g′ , _) , p′) =
    Indep.Polynomial.independent j t h pos h pos (T.stable t) short (T.operation t) g g′ p p′

  opaque
    finite : ∀ t → PT.∥ Σ (LoopMap j (T.m t)) (V.restriction-stable t) ∥₁
    finite t = PT.map (λ where
        (e , cmp) → e , Bars.Comparison.stable j (T.m t) h (fst cycle) e cmp (T.operation (suc t)) r)
      (Maps.At.compatible-map j (T.m t) (≤-trans zero-<suc (T.stable t)))
      where
      r : restrict j (T.m (suc t)) (T.m (suc t) + h) (T.operation (suc t)) ≡ bar j (suc h) (T.m (suc t)) cycle
      r = L j (suc h) (T.m (suc t)) cycle (≤-+-≤ (pow2-positive 0) pos)
        (≤-+-≤ (pow2-mono (zero-≤ {n = j})) (≤-refl {m = h})) (T.stable (suc t)) .fst .snd

  -- No prescribed lift, no suspension, and no specific coefficient are
  -- required in this witness. It is eliminated only into set equalities.
  Detected : Type
  Detected = PT.∥ Σ[ l ∈ V.Lift 0 ] (¬ (V.value 0 l ≡ zeroH (T.m 0 + h))) ∥₁

  opaque
    from-detection : Detected → ∀ t → CriticalValue j t b
    from-detection det t = Eval.Propagate.all-suspensions j b bottom (PT.map fst det) finite t (independent t)
      where
      bottom : CriticalValue j 0 b
      bottom g point covers = PT.rec (ST.squash₂ _ _) (λ where
        (l , nz) → independent 0 ((g , point) , covers) l
          ∙ nonzero-power (h + pow2 (predℕ j)) (T.m 0 + h) (T.output-degree 0) (V.value 0 l) nz) det
