{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesKunnethInputs where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.ActionLaws using (zeroH)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.FiberBottomRank as Bottom
open import Hopf.LowValues using (m)
import Hopf.CriticalEvaluationCore as S
import Hopf.LowValuesKunnethConsumer as Consumer
import Hopf.LowValuesKunnethComparison as Comparison
import Hopf.LowValuesProductExpansion as Product

-- Both geometric inputs are proved for the actual universal fiber.
-- The finite coordinates are chosen from its finite cohomology groups;
-- their specified cup comparison is detected on sphere coordinates.

bottom-rank : (j : ℕ) → 1 ≤ j → (x : S.H (m j) (S.F j (m j)))
  → (x ≡ zeroH (m j)) ⊎ (x ≡ S.u j (m j))
bottom-rank j eligible = Bottom.bottom-rank j (m j)
  (subst (2 ≤_) (sym (double-as-sum (pow2 j)))
    (≤-+-≤ (pow2-positive j) (pow2-positive j)))

finite-coordinates : (j t : ℕ) → 1 ≤ j
  → (positive : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → PT.∥ Consumer.Row.Coordinates j (doubleℕ t) positive short ∥₁
finite-coordinates j t eligible = Comparison.Row.coordinates j (doubleℕ t)

rows : (j t : ℕ) → 1 ≤ j
  → (positive : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → Product.Row.Kunneth j (doubleℕ t) positive short
rows j t eligible positive short =
  Consumer.Row.from-finite-coordinates j (doubleℕ t) positive short
    (bottom-rank j eligible) (finite-coordinates j t eligible positive short)
