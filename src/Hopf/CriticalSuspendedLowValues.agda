module Hopf.CriticalSuspendedLowValues where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.DetectorCartan using (even-row)
open import Hopf.CriticalEvaluationFiber using (Space; LoopMap; loop-map; loop-covers)
open import Hopf.CriticalEvaluationSuspension using (adj; up; up-zero; adj-evaluation)
open import Hopf.LoopingAction using (τ)
import Hopf.CriticalEvaluationCore as S
import Hopf.SuspendedDetectorPolynomial as Polynomial
import Hopf.LiftIndependenceSuspension as Independence
import Hopf.LowValues as Low

private
  pull-compose : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
    → S.pull n (λ x → g (f x)) a ≡ S.pull n f (S.pull n g a)
  pull-compose n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

-- V is propagated for every low class, so no secondary-class stability
-- or C evaluation is needed. Each successor uses an actual loop map.
module At (j : ℕ) (low : Low.V j) where
  h = pow2 j
  b = doubleℕ h
  m : ℕ → ℕ
  m t = t + b
  input : (t : ℕ) → S.H (m t) (S.SuspP t)
  input t = S.σ t b (S.yPow h)

  Lift : ℕ → Type
  Lift t = Σ[ g ∈ (S.SuspP t → S.F j (m t)) ]
    (S.pull (m t) g (S.u j (m t)) ≡ input t)

  Vanishing : (t : ℕ) → Lift t → Type
  Vanishing t l = (e : ℕ) → 0 < e → e < h
    → (η : S.H (m t + e) (S.F j (m t)))
    → S.pull (m t + e) (fst l) η ≡ zeroH (m t + e)

  private
    Good : ℕ → Type
    Good t = Σ (Lift t) (Vanishing t)
    module P = Polynomial.FromRow even-row

    initial : PT.∥ Good 0 ∥₁
    initial = PT.map (λ { ((g , point) , covers) → (g , covers) , low g covers }) (P.Bottom.pointed j)

    advance : (t : ℕ) → Good t → PT.∥ Good (suc t) ∥₁
    advance t (l , kills) = PT.map build (loop-map j (m t))
      where
      Y = Space j (suc (m t))
      build : LoopMap j (m t) → Good (suc t)
      build E = (next , covers) , kills-next
        where
        path = λ x → LoopMap.map E (fst l x)
        next : S.SuspP (suc t) → S.F j (suc (m t))
        next = adj Y path
        covers : S.pull (suc (m t)) next (S.u j (suc (m t))) ≡ input (suc t)
        covers = adj-evaluation Y path (m t) (S.u j (suc (m t)))
          ∙ cong (up (m t)) (pull-compose (m t) (fst l) (LoopMap.map E)
              (τ Y (m t) (S.u j (suc (m t))))
            ∙ cong (S.pull (m t) (fst l)) (loop-covers j (m t) E) ∙ snd l)
        kills-next : Vanishing (suc t) (next , covers)
        kills-next e positive small η = adj-evaluation Y path (m t + e) η
          ∙ cong (up (m t + e))
            (pull-compose (m t + e) (fst l) (LoopMap.map E) (τ Y (m t + e) η)
              ∙ kills e positive small (S.pull (m t + e) (LoopMap.map E) (τ Y (m t + e) η)))
          ∙ up-zero (m t + e)

    witness : (t : ℕ) → PT.∥ Good t ∥₁
    witness zero = initial
    witness (suc t) = PT.rec PT.squash₁ (advance t) (witness t)

    h≤m : (t : ℕ) → h ≤ m t
    h≤m t = ≤-trans (subst (h ≤_) (sym (double-as-sum h)) ≤SumLeft) ≤SumRight

  opaque
    all-suspensions : (t : ℕ) (g : S.SuspP t → S.F j (m t))
      → S.pull (m t) g (S.u j (m t)) ≡ input t
      → (e : ℕ) → 0 < e → e < h → (η : S.H (m t + e) (S.F j (m t)))
      → S.pull (m t + e) g η ≡ zeroH (m t + e)
    all-suspensions t g covers e positive small η = PT.rec (ST.squash₂ _ _)
      (λ { (l , kills) → Independence.Polynomial.independent j t h (pow2-positive j)
        e positive (<≤-trans small (h≤m t)) (<≤-trans small ≤SumLeft)
        η g (fst l) covers (snd l) ∙ kills e positive small η }) (witness t)
