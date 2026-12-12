module Hopf.LowValuesProductDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ; _+_)
open import Cubical.Data.Nat.Order
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.LiftIndependence using (pull-comp)
import Hopf.CriticalEvaluationCore as S
import Hopf.LowValues as L
import Hopf.LowValuesProduct as P
import Hopf.LowValuesDescent as D
import Hopf.LowValuesInduction as Ind
import Hopf.LiftIndependenceSuspension as Lift

module Row (j t : ℕ) (positive : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j)) where
  e = doubleℕ t
  k = suc j
  h = pow2 k
  b = L.m k
  n = b + e
  module R = P.Row j e positive short
  module Drop = D.Drop j b
  Rows : Type
  Rows = (ν : S.H n (S.F j b)) → PT.∥ R.ExpansionFor ν ∥₁

  -- All classes descend along forget in this range. Independence of the
  -- test lift then applies directly to that class, without classifying
  -- its restriction as a linear combination of named cycles.
  step : L.V j → Rows → (g : L.Lift k b (S.yPow h)) (η : S.H n (S.F k b))
    → S.pull n (g .fst) η ≡ zeroH n
  step ih rows g η = cong (S.pull n (g .fst)) (sym (Drop.section n bound η))
    ∙ pull-comp n (g .fst) Drop.drop ν
    ∙ PT.rec (ST.squash₂ _ _) (λ p → independent p ∙ R.cancel-for ih ν p) (rows ν)
    where
    bound = Drop.bound e short
    ν = Drop.descend n bound η
    low : e < h
    low = ≤-trans ≤-sucℕ short
    stable : e < b
    stable = ≤-trans low (subst (h ≤_) (sym (double-as-sum h)) ≤SumLeft)
    independent : (p : R.ExpansionFor ν) →
      S.pull n (λ x → Drop.drop (g .fst x)) ν ≡ S.pull n (R.Data.product (p .fst) .fst) ν
    independent p = Lift.Polynomial.independent j 0 h (pow2-positive k)
      e positive stable low ν (λ x → Drop.drop (g .fst x)) (R.Data.product (p .fst) .fst)
      (g .snd) (R.Data.product (p .fst) .snd)

ProductRows : Type
ProductRows = ∀ j t → 1 ≤ j → (pos : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → Row.Rows j t pos short

induct : ProductRows → (k : ℕ) → L.V k
induct rows = Ind.inductStep λ j t high pos short ih → Row.step j t pos short ih (rows j t high pos short)
