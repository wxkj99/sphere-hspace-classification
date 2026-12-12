{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridKernelPosition where

-- Glue the canonical source/target-arrow calculation into the exact
-- AtBottom cell, retaining its actual position and bound witnesses.
-- The arrows are still the actual CellStep arrows, not arbitrary maps.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.Ring using (Ring)
open import Bott.Algebra.ModuleHomologyWindow
open import Bott.Algebra.TwoTermChainComparison
open import Hopf.StableRecognitionFiniteComparisonReverse using (MapCoordinates)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonReverse as Reverse
import Hopf.StableRecognitionGridKernelCoordinates as Coordinates

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid R
    module V = Reverse.Reverse R
    module K = Coordinates.Over R

  module At {D k s : ℕ} {C N : G.Comparison}
    (step : G.PageStep D s C N) (bound : suc k ≤ D)
    (a : ℕ) (position : a + suc (suc s) ≡ suc k) where
    private
      module Bottom = V.AtBottom step bound
      module Source = G.CellStep (Bottom.source-cell a position)
      module H = InducedWindow Source.window-map

      bottom-total : suc k + 0 ≤ D
      bottom-total = subst (_≤ D) (sym (+-zero (suc k))) bound

      bottom-height : 0 < D
      bottom-height = <≤-trans zero-<suc bound

    canonical-total : (a + suc (suc s)) + 0 ≤ D
    canonical-total = subst (_≤ D) (sym (cong (_+ 0) position)) bottom-total

    canonical-bottom : G.CellStep s (a + suc (suc s)) 0 C N
    canonical-bottom = step (a + suc (suc s)) 0 canonical-total bottom-height

    module Canonical = K.At s a C N canonical-bottom (Bottom.source-cell a position)

    private
      Index : Type ℓ
      Index = Σ[ column ∈ ℕ ] G.CellStep s column 0 C N

      Result : Index → Type ℓ
      Result (column , cell) = MapCoordinates
        (fst (Induced.H₁-map (InducedWindow.boundary-chain (G.CellStep.window-map cell))))
        (fst H.cycle-map)

      total-path : PathP (λ i → position i + 0 ≤ D) canonical-total bottom-total
      total-path = isProp→PathP (λ i → isProp≤ {m = position i + 0} {n = D})
        canonical-total bottom-total

      cell-path : Path Index (a + suc (suc s) , canonical-bottom) (suc k , Bottom.bottom)
      cell-path = ΣPathP (position , λ i → step (position i) 0
        (total-path i) bottom-height)

    from-arrows : Canonical.SourceArrow → Canonical.TargetArrow
      → MapCoordinates (fst Bottom.K.H₁-map) (fst H.cycle-map)
    from-arrows source-arrow target-arrow = transport (cong Result cell-path)
      (Canonical.FromArrows.coordinates source-arrow target-arrow)
