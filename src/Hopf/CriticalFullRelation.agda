{-# OPTIONS --safe #-}
module Hopf.CriticalFullRelation where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as Empty
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.RelationDefinitions
import Hopf.RelationRows as Rows
import Hopf.RelationGenerationCore as G

complete : ∀ {k} → Rows.Colon k → Rows.RowExact k k → Rows.CompleteColon k
complete {k} lower top j bound with ≤-split bound
... | inl below = lower j below
... | inr equal = subst (λ j → Rows.RowExact k j) (sym equal) top

-- The full-prefix interface returns the actual relationSum used by the
-- geometric evaluator. The sole added algebraic premise is the top row.
module At (Z : NormalizedFamily) (k : ℕ) where
  module R = Rows.At Z k
  private
    row : ∀ (a : Coefficients k) j → j ≤ k → L k (total k)
    row a j w l u d p = fold≤ j _+A_
      (λ i h → pickJ k zeroOp (λ t → scaled Z a t l u d p) i j h w)

    row-end : ∀ a → relationSum Z a ≡ R.prefixSum a k ≤-refl
    row-end a i l u d p = G.fold-cong k _ _ (λ j w → cong (λ y → row a j y l u d p)
      (isProp≤ w (≤-trans w ≤-refl))) i

    extend-self : (v : L k (total k)) → G.extend ≤-refl v ≡ v
    extend-self v i l h d p = cell l h d p i
      where
      cell : ∀ l h d p → G.extend ≤-refl v l h d p ≡ v l h d p
      cell l h d p with ≤Dec l k
      ... | yes a = cong (λ h → v l h d p) (isProp≤ a h)
      ... | no bad = Empty.rec (bad h)

  expand : Rows.CompleteColon k → (v : Cycle k (total k))
    → Σ[ a ∈ Coefficients k ] (relationSum Z a ≡ fst v)
  expand exact v = fst result , row-end (fst result) ∙ snd result ∙ extend-self (fst v)
    where result = R.from-complete-cycle exact k ≤-refl v
