{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparisonBounded where

-- Bounded reverse comparison, including the outer column induction.
-- The starting-page hypothesis is supplied as actual finite coefficient
-- coordinates and the actual pointwise comparison formula. Thus merely
-- knowing that both sides have abstract tensor decompositions is not enough.
-- This module proves the general algebraic theorem; it does not assert
-- that the actual Serre pages or their coordinate data have been built.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionFiniteComparison
open import Hopf.StableRecognitionFiniteComparisonTower
open import Hopf.StableRecognitionFiniteComparisonBounds
open import Hopf.StableRecognitionFiniteComparisonGrid
open import Hopf.StableRecognitionFiniteComparisonReverse

module Bounded {ℓ : Level} (R : Ring ℓ) where
  module G = FiniteGrid R
  module V = Reverse R
  open G

  BottomThrough : ℕ → Comparison → Type ℓ
  BottomThrough k C = (p : ℕ) → p ≤ k → isEquiv (fst (Comparison.map C p 0))

  record InitialCoordinates (D : ℕ) (C : Comparison) : Type (ℓ-suc ℓ) where
    private
      module C = Comparison C
    field
      rank : (q : ℕ) → q < D → ℕ
      source-coordinates : (p q : ℕ) → p + q ≤ D → (height : q < D)
        → fst (C.source p q) ≃ (Fin (rank q height) → fst (C.source p 0))
      target-coordinates : (p q : ℕ) → p + q ≤ D → (height : q < D)
        → fst (C.target p q) ≃ (Fin (rank q height) → fst (C.target p 0))
      comparison-formula : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
        (x : fst (C.source p q))
        → (λ i → fst (C.map p 0) (fst (source-coordinates p q total height) x i))
          ≡ fst (target-coordinates p q total height) (fst (C.map p q) x)

    cell-equivalence : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
      → isEquiv (fst (C.map p 0)) → isEquiv (fst (C.map p q))
    cell-equivalence p q total height bottom-proof = AcrossEquivalences.equivalence
      (source-coordinates p q total height) (target-coordinates p q total height)
      (fst (C.map p q)) (λ v i → fst (C.map p 0) (v i))
      (comparison-formula p q total height)
      (LeftModuleStr.is-set (snd (C.target p q)))
      (snd (equivΠCod (λ (_ : Fin (rank q height)) → fst (C.map p 0) , bottom-proof)))

    initialize : (k : ℕ) → BottomThrough k C → Invariant D k 0 C
    initialize k lower-columns = initial-iso , initial-mono
      where
      initial-iso : IsoRegionHolds D k 0 C
      initial-iso p q (total , column) = cell-equivalence p q
        (<-weaken total) (<-+-transˡ total) (lower-columns p (≤-+-transʳ column))

      initial-mono : MonoRegionHolds D k 0 C
      initial-mono p q (total , height , column) = equiv-injective
        (cell-equivalence p q total height (lower-columns p column))

  extend-bottom : ∀ {k C} → BottomThrough k C
    → isEquiv (fst (Comparison.map C (suc k) 0)) → BottomThrough (suc k) C
  extend-bottom {k} {C} previous newest p bound with <-split {m = p} {n = suc k} (suc-≤-suc bound)
  ... | inl below = previous p (pred-≤-pred below)
  ... | inr same = subst (λ j → isEquiv (fst (Comparison.map C j 0))) (sym same) newest

  bounded-reverse : ∀ {D C n} (pages : Pages D 0 C n)
    → InitialCoordinates D C
    → isEquiv (fst (Comparison.map C 0 0))
    → V.Stable pages
    → ((k : ℕ) (bound : suc k ≤ D) → V.CoherentAtBottom k bound pages)
    → BottomThrough D C
  bounded-reverse {D} {C} pages coordinates zero-iso stable coherent = go D ≤-refl
    where
    go : (k : ℕ) → k ≤ D → BottomThrough k C
    go zero bound p p≤zero =
      subst (λ j → isEquiv (fst (Comparison.map C j 0))) (sym (≤0→≡0 p≤zero)) zero-iso
    go (suc k) bound = extend-bottom {k = k} {C = C} previous
      (V.bottom-descent pages (InitialCoordinates.initialize coordinates k previous)
        bound (coherent k bound) stable)
      where
      previous : BottomThrough k C
      previous = go k (≤-trans ≤-sucℕ bound)
