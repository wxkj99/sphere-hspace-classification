{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelGeometricKernelLinks where

-- For a comparison step with the specified actual model and geometric
-- differentials, bottom-kernel gluing is fully supplied.  This does
-- NOT construct a missing comparison step: the final Phi instance
-- must supply that already proved step and its two literal d choices.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Hopf.StableRecognitionDerivedIndices using (guard)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonReverse as Reverse
import Hopf.StableRecognitionBorelPages as Pool
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionDerivedFinitePages as Geometric
import Hopf.StableRecognitionBorelGridArrowCoherence as ModelArrow
import Hopf.StableRecognitionDerivedGridArrowCoherence as ActualArrow
import Hopf.StableRecognitionGridKernelPosition as Position

module G = Grid.FiniteGrid Integral.ℤRing

module At (B : Type) (F : B → Type) (D s : ℕ) (pages : suc s ≤ guard D)
  (pool : Pool.Pool)
  (current : G.GridMap (Model.Model.page pool s) (Geometric.At.page B F D s))
  (next : G.GridMap (Model.Model.page pool (suc s)) (Geometric.At.page B F D (suc s))) where
  private
    module M = Model.Model pool
    module E = Geometric.At B F D
    module R = Reverse.Reverse Integral.ℤRing
    module P = Position.Over Integral.ℤRing

  comparison : G.Comparison
  comparison .G.Comparison.source = M.page s
  comparison .G.Comparison.target = E.page s
  comparison .G.Comparison.map = current

  next-comparison : G.Comparison
  next-comparison .G.Comparison.source = M.page (suc s)
  next-comparison .G.Comparison.target = E.page (suc s)
  next-comparison .G.Comparison.map = next

  collar : D ≤ guard D
  collar = ≤-suc (≤-suc ≤-refl)

  module FromStep (step : G.PageStep D s comparison next-comparison)
    (source-choice : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
      → G.CellStep.source-differential (step p q total height) ≡ M.differential s p q)
    (target-choice : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
      → G.CellStep.target-differential (step p q total height)
        ≡ E.Step.differential s p q pages (≤-trans total collar)) where

    links : (k : ℕ) (bound : suc k ≤ D) → R.AtBottom.KernelLinks step bound
    links k bound a position = K.from-arrows source-arrow target-arrow
      where
      module Bottom = R.AtBottom step bound
      module K = P.At step bound a position
      module C = K.Canonical
      source-total = fst (Bottom.source-region a position)
      source-height = fst (snd (Bottom.source-region a position))
      bottom-height = <≤-trans zero-<suc bound
      module MA = ModelArrow.At s (Pool.labels (suc s) (Pool.advance s pool)) a 0
      module EA = ActualArrow.At B F D s a 0 pages
        (≤-trans K.canonical-total collar) (≤-trans source-total collar)

      source-arrow : C.SourceArrow
      source-arrow x = cong (λ d → fst (G.Differential.up d) x)
          (source-choice (a + suc (suc s)) 0 K.canonical-total bottom-height)
        ∙ MA.same-arrow x
        ∙ cong (λ d → fst (LinearIso.forward C.source-out)
            (fst (G.Differential.down d) (fst (LinearIso.forward C.source-in) x)))
          (sym (source-choice a (suc s) source-total source-height))

      target-arrow : C.TargetArrow
      target-arrow x = cong (λ d → fst (G.Differential.up d) x)
          (target-choice (a + suc (suc s)) 0 K.canonical-total bottom-height)
        ∙ EA.same-arrow x
        ∙ cong (λ d → fst (LinearIso.forward C.target-out)
            (fst (G.Differential.down d) (fst (LinearIso.forward C.target-in) x)))
          (sym (target-choice a (suc s) source-total source-height))
