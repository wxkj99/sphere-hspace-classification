module Hopf.CriticalDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp.Base using (north; south; merid)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Sphere.WhiteheadSquareStability using (suspend-reflects-zero)
open import Hopf.CriticalEvaluationCore
open import Hopf.CriticalEvaluationSuspension using (up; up-zero)
open import Hopf.CriticalEvaluationFiber using (LoopMap)
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.SquareStability using (sqClass)
open import Hopf.SuspendedDetectorSquare using (suspend-square)
import Hopf.SuspendedDetectorLift as Lifts
import Hopf.CriticalEvaluation as Eval
import Hopf.CriticalPropagation as Propagate
import Hopf.LiftIndependenceSuspension as Indep

private
  same-susp : ∀ {X : Type} n (a : H n X) → up n a ≡ suspend-class n a
  same-susp n = ST.elim (λ _ → ST.isSetPathImplicit) λ f → cong ST.∣_∣₂ (funExt λ where
    north → refl
    south → refl
    (merid a i) → refl)

  lower-zero : ∀ (X : Pointed₀) n → 1 ≤ n → ∀ r → r ≤ n → (a : H n (typ X))
    → sqClass (suc n) r (up n a) ≡ zeroH (suc (n + r))
    → sqClass n r a ≡ zeroH (n + r)
  lower-zero X zero b = Empty.rec (¬-<-zero b)
  lower-zero X (suc n) _ r le a eq = suspend-reflects-zero (n + r) X (sqClass (suc n) r a)
    (sym (cong (sqClass (suc (suc n)) r) (same-susp (suc n) a) ∙ suspend-square n r le X a) ∙ eq)

module At (j : ℕ) (b : 2 ≤ j) where
  private
    module T t = Critical j t b
    module V t = Eval.Level j t b
    module Pr = Propagate.At j b
    h = pow2 j
    pos = pow2-positive j
    m : ℕ → ℕ
    m t = T.m t
    positive : ∀ t → 1 ≤ m t
    positive t = ≤-trans zero-<suc (T.stable t)
    short : h < pow2 (suc j)
    short = ≤-+-≤ pos (≤-refl {m = h})
    X : ℕ → Pointed₀
    X t = SuspP t , baseP t
    module Build (t : ℕ) = Lifts.At j (m t) (positive t) (SuspP t , baseP t)

  -- The comparison maps in the height calculation need not preserve
  -- the chosen basepoint. One unbased witness at any finite shift works.
  Witness : ℕ → Type
  Witness t = Σ[ g ∈ (SuspP t → F j (m t)) ]
    ((pull (m t) g (u j (m t)) ≡ T.input t)
     × (¬ (pull (m t + h) g (T.operation t) ≡ zeroH (m t + h))))

  Observation : Type
  Observation = PT.∥ Σ ℕ Witness ∥₁

  private
    vanishing : ∀ t → Witness t → Build.Vanishing t (T.input t)
    vanishing t (g , cov , _) l le = cong (sqClass (m t) (pow2 l)) (sym cov)
      ∙ cong ST.∣_∣₂ (funExt λ x i → snd (g x) i l le)

    not-zero : ∀ t → Witness t → (l : V.Lift t) → ¬ (V.value t l ≡ zeroH (m t + h))
    not-zero t (g , cov , nz) ((g′ , _) , cov′) p = nz
      (Indep.Polynomial.independent j t h pos h pos (T.stable t) short (T.operation t) g g′ cov cov′ ∙ p)

    -- Desuspend the vanishing equations, never the map g. These
    -- equations give existence of a fresh pointed lift one level down.
    previous : ∀ t → Witness (suc t) → PT.∥ V.Lift t ∥₁
    previous t a = Build.pointed-lift t (T.input t) λ l le →
      lower-zero (SuspP t , baseP t) (m t) (positive t) (pow2 l)
        (≤-trans (pow2-mono le) (≤-trans ≤-sucℕ (T.stable t))) (T.input t) (vanishing (suc t) a l le)

    backwards : ∀ t → Witness (suc t) → V.Lift t → (e : LoopMap j (m t))
      → V.restriction-stable t e → Witness t
    backwards t a l@((g , _) , cov) e r = g , cov , λ path →
      not-zero (suc t) a (V.next t e l) (V.next-value t e r l
        ∙ cong (up (m t + h)) path ∙ up-zero (m t + h))

    bottom : ∀ t → Witness t → Pr.Detected
    bottom zero a = PT.map (λ l → l , not-zero 0 a l)
      (Build.pointed-lift 0 (T.input 0) (vanishing 0 a))
    bottom (suc t) a = PT.rec2 PT.squash₁
      (λ l e → bottom t (backwards t a l (fst e) (snd e))) (previous t a) (Pr.finite t)

  opaque
    all-values : Observation → ∀ t → CriticalValue j t b
    all-values o = Pr.from-detection (PT.rec PT.squash₁ (λ a → bottom (fst a) (snd a)) o)
