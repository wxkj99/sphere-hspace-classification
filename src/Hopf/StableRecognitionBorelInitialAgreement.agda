{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialAgreement where

-- A different concrete formula for the same initial comparison needs
-- agreement only on C_D.  Transfer the finite coefficient coordinates
-- and the origin equivalence without assuming anything in height D.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid R
    module B = Bounded.Bounded R

  module At (D : ℕ) (positive : 0 < D) (C : G.Comparison)
    (old : B.InitialCoordinates D C)
    (old-zero : isEquiv (fst (G.Comparison.map C 0 0)))
    (map : G.GridMap (G.Comparison.source C) (G.Comparison.target C))
    (agrees : (p q : ℕ) → p + q ≤ D → q < D
      → (v : fst (G.Comparison.source C p q))
      → fst (map p q) v ≡ fst (G.Comparison.map C p q) v) where
    private
      module C = G.Comparison C
      module Old = B.InitialCoordinates old

      bottom-bound : ∀ {p q} → p + q ≤ D → p + 0 ≤ D
      bottom-bound {p} total = subst (_≤ D) (sym (+-zero p)) (≤-+-transʳ total)

    comparison : G.Comparison
    G.Comparison.source comparison = C.source
    G.Comparison.target comparison = C.target
    G.Comparison.map comparison = map

    initial-coordinates : B.InitialCoordinates D comparison
    B.InitialCoordinates.rank initial-coordinates = Old.rank
    B.InitialCoordinates.source-coordinates initial-coordinates = Old.source-coordinates
    B.InitialCoordinates.target-coordinates initial-coordinates = Old.target-coordinates
    B.InitialCoordinates.comparison-formula initial-coordinates p q total height v =
      funExt (λ i → agrees p 0 (bottom-bound total) positive
        (fst (Old.source-coordinates p q total height) v i))
      ∙ Old.comparison-formula p q total height v
      ∙ cong (fst (Old.target-coordinates p q total height))
        (sym (agrees p q total height v))

    zero-equivalence : isEquiv (fst (map 0 0))
    zero-equivalence = subst isEquiv
      (sym (funExt (agrees 0 0 zero-≤ positive))) old-zero
