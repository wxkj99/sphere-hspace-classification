{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesKunnethConsumer where

open import Cubical.Foundations.Prelude hiding (Lift; lower)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.LowFiberConnectivity using (fiber-connected)
open import Hopf.BoundedKunnethEvaluation using (K; MapK)
import Hopf.BoundedKunnethExternal as External
import Hopf.LowValuesKunnethShape as Shape
import Hopf.LowValuesProductExpansion as Product
import Hopf.CriticalEvaluationCore as S

private
  arrange : ∀ a r s → (a + r) + (a + s) ≡ (a + (r + s)) + a
  arrange a r s = solveℕ!

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module P = Product.Row j e positive short
  module N = Shape.Row j e positive short
  open P using (n; Shape; ExpansionFor; Kunneth)
  open P.Lift using (a; b; X; X∙; UniversalLift; on-product)
  open N using (BottomRank)

  opaque
    grade : ∀ r s → r + s ≡ e → (a + r) +' (a + s) ≡ n
    grade r s balance = +'≡+ (a + r) (a + s) ∙ organize
      ∙ cong (λ t → (a + t) + a) balance ∙ sym (+'≡+ (a + e) a) ∙ P.grade
      where
      organize : (a + r) + (a + s) ≡ (a + (r + s)) + a
      organize = arrange a r s

  -- A finite catalogue of actual pointed cohomology representatives.
  -- The remaining assertion is about its specific cup-sum comparison.
  record Coordinates : Type where
    field
      count : ℕ
      r s : Fin count → ℕ
      balance : ∀ i → r i + s i ≡ e
      β : (i : Fin count) → X∙ →∙ K (a + s i)
    degrees = λ i → grade (r i) (s i) (balance i)
    module Model = External.Model X∙ n a count
      (λ i → a + r i) (λ i → a + s i) degrees (λ i → ≤SumLeft) β
    field
      comparison : Model.M.Comparison

  module Build (bottom : BottomRank) (coordinates : Coordinates) where
    open Coordinates coordinates
    module D = Model.Decompose comparison X∙ (fiber-connected j a)
    module Normalize = N.Normalize bottom

    opaque
      decompose : (f : X∙ →∙ MapK X∙ n)
        → Σ[ t ∈ Shape ]
          (ST.∣ (λ xy → f .fst (xy .fst) .fst (xy .snd)) ∣₂ ≡ Shape.sum t)
      decompose f = normalized .fst ,
        External.Model.Decompose.class-formula X∙ n a count
          (λ i → a + r i) (λ i → a + s i) degrees (λ i → ≤SumLeft) β
          comparison X∙ (fiber-connected j a) f ∙ normalized .snd
        where
        α : (i : Fin count) → S.H (a + r i) X
        α = External.Model.Decompose.coefficient X∙ n a count
          (λ i → a + r i) (λ i → a + s i) degrees (λ i → ≤SumLeft) β
          comparison X∙ (fiber-connected j a) f
        βH : (i : Fin count) → S.H (a + s i) X
        βH i = ST.∣ β i .fst ∣₂
        total : P.C n
        total = External.sumH n count
          (λ i → N.cross (a + r i) (a + s i) (degrees i) (α i) (βH i))
        normalized : Σ[ t ∈ Shape ] (total ≡ Shape.sum t)
        normalized = Shape.Row.Normalize.finite j e positive short bottom
          count r s balance degrees α βH

    opaque
      raw : (T : UniversalLift) (f : (S.F j b , S.f₀ j b) →∙ K n)
        → ExpansionFor T ST.∣ f .fst ∣₂
      raw T f = decompose curried .fst ,
        cong ST.∣_∣₂ (funExt λ xy → sym
          (External.curry-smash-β X∙ X∙ n pointed (xy .fst) (xy .snd)))
        ∙ decompose curried .snd
        where
        pointed : P.Lift.Cup.domain →∙ K n
        pointed = f ∘∙ T .fst
        curried : X∙ →∙ MapK X∙ n
        curried = External.curry-smash X∙ X∙ n pointed

    opaque
      kunneth : Kunneth
      kunneth T ν = PT.rec PT.squash₁ choose
        (External.pointed-representative (S.F j b , S.f₀ j b) n degree-positive ν)
        where
        choose : (Σ[ f ∈ ((S.F j b , S.f₀ j b) →∙ K n) ] (ST.∣ f .fst ∣₂ ≡ ν))
          → PT.∥ ExpansionFor T ν ∥₁
        choose representative = PT.∣ raw T (representative .fst) .fst ,
          (sym (cong (S.pull n (on-product T)) (representative .snd))
            ∙ raw T (representative .fst) .snd) ∣₁
        degree-positive : 1 ≤ n
        degree-positive = ≤-trans b-positive ≤SumLeft
          where
          b-positive : 1 ≤ b
          b-positive = subst (1 ≤_) (sym (double-as-sum (pow2 (suc j))))
            (≤-trans (pow2-positive (suc j)) ≤SumLeft)

  opaque
    from-coordinates : BottomRank → Coordinates → Kunneth
    from-coordinates = Build.kunneth

  -- Basis selection need only exist propositionally. It is eliminated
  -- into the same propositional truncation used by the original theorem.
  opaque
    from-finite-coordinates : BottomRank → PT.∥ Coordinates ∥₁ → Kunneth
    from-finite-coordinates bottom finite T ν = PT.rec PT.squash₁
      (λ coordinates → from-coordinates bottom coordinates T ν) finite
