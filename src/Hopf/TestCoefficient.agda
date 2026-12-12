module Hopf.TestCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice; subst⁻Subst)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; predℕ; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_; isProp¬)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.Algebra as A
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalEvaluationCore as Core
import Hopf.ActionLaws as W
import Hopf.FiberRestriction as FR
import Hopf.TestCoefficientInputs as Inputs
import Hopf.TestCoefficientFold as Fold
import Hopf.TestCoefficientAlgebra as Alg
import Hopf.TestCoefficientIndices as Idx

private
  forget-self : ∀ k m (f : S.F k m) → S.forget k k m ≤-refl f ≡ f
  forget-self k m (x , p) i = x , λ j l le → p j l (isProp≤ (≤-trans le ≤-refl) le i)
  pull-self : ∀ k m n (a : S.H n (S.F k m)) → S.pull n (S.forget k k m ≤-refl) a ≡ a
  pull-self k m n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ f i → ST.∣ (λ x → f (forget-self k m x i)) ∣₂)

module At (k : ℕ) (high : 3 ≤ k) where
  open Inputs.At k high
  module Index = Idx.At k high
  module C = Core.Critical k 1 k≥2
  private
    corner = A.distinguished k high
    r = A.bDegree k
    a = A.coefficients k high
    d = h + h
  module Family (m : ℕ) where
    Bounds = (t : A.J k) → A.weight t ≤ m
    Degrees = (t : A.J k) → (m + Index.e t) + r t ≡ m + d
    θ : Bounds → (t : A.J k) → S.H (m + Index.e t) (S.F k m)
    θ bound t = S.pull (m + Index.e t) (S.forget (A.jOf t) k m (A.j≤k t))
      (S.φ (A.iOf t) (A.jOf t) m (A.i≤j t) (A.gap t) (bound t))
    term : Bounds → Degrees → A.J k → S.H (m + d) (S.F k m)
    term bound grade t = subst (λ n → S.H n (S.F k m)) (grade t) (S.act (m + Index.e t) (r t) (a t) (θ bound t))
    rhs : Bounds → Degrees → S.H (m + d) (S.F k m)
    rhs bound grade = A.foldJ k (W.zeroH (m + d)) (W.plusH (m + d)) (term bound grade)

  module On (lifts : LiftPair) (low : LowValues) (critical : T.CriticalValue) (small : Small)
    (bound : Family.Bounds T.m) (grade : Family.Degrees T.m) where
    open LiftPair lifts
    open Family T.m
    private
      module I = Index.On lifts
      N = T.m + d
      H : ℕ → Type
      H v = S.H v Y
      z = W.zeroH {Y} N
      plus = W.plusH {Y} N
      P = S.pull N g
      f = term bound grade
      ψ = θ bound
      p = A.distinguishedDegree k high
      s = T.m + h
      gc : s + h ≡ N
      gc = sym (cong (s +_) p) ∙ grade corner

      nat-act : (t : A.J k) → P (f t) ≡ subst H (grade t)
        (S.act (T.m + Index.e t) (r t) (a t) (S.pull (T.m + Index.e t) g (ψ t)))
      nat-act t = sym (substCommSlice (λ v → S.H v (S.F k T.m)) H (λ v → S.pull v g) (grade t)
        (S.act (T.m + Index.e t) (r t) (a t) (ψ t))) ∙ cong (subst H (grade t))
        (sym (W.act-pull (T.m + Index.e t) (r t) (a t) g (ψ t)))
      zero-term : ∀ t → S.pull (T.m + Index.e t) g (ψ t) ≡ W.zeroH (T.m + Index.e t) → P (f t) ≡ z
      zero-term t van = nat-act t ∙ cong (subst H (grade t))
        (cong (S.act (T.m + Index.e t) (r t) (a t)) van ∙ W.act-zero {Y} (T.m + Index.e t) (r t) (a t))
        ∙ W.zero-cast {Y} (grade t)

      corner-input : S.pull s g (ψ corner) ≡ T.output
      corner-input = cong (S.pull s g) (pull-self k T.m s (S.φ 0 k T.m zero-≤ (A.gap corner) (bound corner)) ∙
        (λ i → S.φ 0 k T.m zero-≤ (isProp¬ (k ≡ 1) (A.gap corner) C.gap i) (isProp≤ (bound corner) C.stable i)))
        ∙ critical g pointed covers

      graded : PathP (λ i → s + p i ≡ N) (grade corner) gc
      graded = toPathP {A = λ i → s + p i ≡ N} (isSetℕ _ _ _ _)
      corner-action : P (f corner) ≡ subst H gc (S.act s h (A.Sq h) T.output)
      corner-action = nat-act corner
        ∙ cong (λ x → subst H (grade corner) (S.act s (r corner) (a corner) x)) corner-input
        ∙ (λ i → subst H (graded i) (S.act s (p i) (subst-filler A.Op p (a corner) i) T.output))
        ∙ cong (subst H gc) (Alg.corner-square k high s T.output small)

    -- Exact evaluation on the chosen lift, not just nonvanishing of a formal coefficient.
    evaluate : P (rhs bound grade) ≡ subst H gc (S.act s h (A.Sq h) T.output)
    evaluate = FR.FoldMap.pairs P (W.plusH N) plus (λ x y → sym (W.pull-plus N g x y))
        k (W.zeroH {S.F k T.m} N) z f (λ t → P (f t)) refl (λ t → refl)
      ∙ Fold.Collapse.one-corner z plus (E.lUnitₕ N {G = ℤ/2}) (E.rUnitₕ N {G = ℤ/2}) k high (λ t → P (f t))
        (λ t below → zero-term t (I.lower low t below (ψ t)))
        (λ t _ pos → zero-term t (I.positive-column t pos (ψ t)))
      ∙ corner-action

    detect : Nonzero → ¬ (rhs bound grade ≡ W.zeroH N)
    detect nz van = nz (sym (subst⁻Subst H gc (S.act s h (A.Sq h) T.output))
      ∙ cong (subst H (sym gc)) (sym evaluate ∙ cong P van) ∙ W.zero-cast {Y} (sym gc))

  -- Change the base degree only once, after testing: T.m uses doubleℕ
  -- whereas Decomposition uses 2^k + 2^k. No proof-irrelevance assumption
  -- on choices of lifts, secondary classes, or coefficients is involved.
  test-coefficient : PT.∥ LiftPair ∥₁ → Small → Nonzero → LowValues → T.CriticalValue
    → (bound : Family.Bounds (suc d)) (grade : Family.Degrees (suc d))
    → ¬ (Family.rhs (suc d) bound grade ≡ W.zeroH (suc d + d))
  test-coefficient pair small nz low critical = subst Motive (cong suc (double-as-sum h)) at-test
    where
    Motive : ℕ → Type
    Motive m = (bound : Family.Bounds m) (grade : Family.Degrees m) → ¬ (Family.rhs m bound grade ≡ W.zeroH (m + d))
    at-test : Motive T.m
    at-test bound grade van = PT.rec Empty.isProp⊥ (λ lifts → On.detect lifts low critical small bound grade nz van) pair
