{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesKunnethBases where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Data.FinData.Properties using (toℕ<n)
open import Cubical.Data.FinData.FiniteChoice using (choice)
open import Cubical.Data.SumFin.Properties using (FinData≃SumFin)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Data.FinSet.Constructors using (isFinOrdΣ)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.BoundedKunnethEvaluation using (K)
import Hopf.BoundedKunnethCohomologyBasis as Basis
import Hopf.BoundedKunnethExternal as External
import Hopf.FiberFiniteCohomology as Finite
import Hopf.LowValuesKunnethConsumer as Consumer
import Hopf.LowValuesProductExpansion as Product

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module P = Product.Row j e positive short
  module C = Consumer.Row j e positive short
  open P.Lift using (a; X; X∙)

  Bases : Type
  Bases = (s : Fin (suc e)) → Basis.At.PointedBasis X∙ (a + toℕ s)

  opaque
    bases : PT.∥ Bases ∥₁
    bases = choice _ λ s → Basis.At.from-finite X∙ (a + toℕ s)
      (≤-trans (≤-trans ≤-sucℕ a-positive) ≤SumLeft)
      (Finite.finite j a (toℕ s) a-positive
        (subst (suc (toℕ s) <_) (sym (double-as-sum (pow2 j)))
          (≤-trans (suc-≤-suc (suc-≤-suc (pred-≤-pred (toℕ<n s)))) short))
        (≤-trans (suc-≤-suc (pred-≤-pred (toℕ<n s))) (≤-trans ≤-sucℕ short)))
      where
      a-positive : 2 ≤ a
      a-positive = subst (2 ≤_) (sym (double-as-sum (pow2 j)))
        (≤-+-≤ (pow2-positive j) (pow2-positive j))

  -- The finite catalogue contains actual cocycles, with each chosen basis
  -- retained so its later homotopy-group calculation is auditable.
  module Catalogue (chosen : Bases) where
    private
      size : Fin (suc e) → ℕ
      size s = Basis.At.PointedBasis.count (chosen s)
      Index : Type
      Index = Σ[ s ∈ Fin (suc e) ] Fin (size s)
      ordered : isFinOrd Index
      ordered = isFinOrdΣ _ (suc e , FinData≃SumFin) _ (λ s → size s , FinData≃SumFin)

    count : ℕ
    count = ordered .fst
    index : Fin count ≃ Index
    index = compEquiv FinData≃SumFin (invEquiv (ordered .snd))
    level : Fin count → Fin (suc e)
    level i = index .fst i .fst
    s r : Fin count → ℕ
    s i = toℕ (level i)
    r i = e ∸ s i
    balance : (i : Fin count) → r i + s i ≡ e
    balance i = ≤-∸-+-cancel (pred-≤-pred (toℕ<n (level i)))
    β : (i : Fin count) → X∙ →∙ K (a + s i)
    β i = Basis.At.PointedBasis.β (chosen (level i)) (index .fst i .snd)

    module Model = External.Model X∙ P.n a count
      (λ i → a + r i) (λ i → a + s i)
      (λ i → C.grade (r i) (s i) (balance i)) (λ _ → ≤SumLeft) β

    -- This is the exact coordinate data of the original consumer.
    complete : Model.M.Comparison → C.Coordinates
    complete equivalent = record
      { count = count ; r = r ; s = s ; balance = balance ; β = β ; comparison = equivalent }
