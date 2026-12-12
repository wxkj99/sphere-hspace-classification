{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualUpperSquare where

-- The original incoming square for the SAME actual Phi.  The actual
-- outgoing square, model same-arrow law and geometric same-arrow law
-- are all supplied here, rather than left as comparison hypotheses.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridUpperFromLower as Upper
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelActualLowerSquare as Lower
import Hopf.StableRecognitionBorelGridArrowCoherence as SourceArrow
import Hopf.StableRecognitionDerivedGridArrowCoherence as TargetArrow

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module M = Model.Model A.B.pool
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module Phi = Actual.At m positive Q k (<-weaken pages)
    module G = Grid.FiniteGrid Integral.ℤRing
    module U = Upper.Over Integral.ℤRing (guard D) k (M.page k) (P.page k) Phi.map
      (M.differential k) (λ p q total → P.Step.differential k p q pages total)

    source-arrow : U.SourceArrow
    source-arrow a b = SourceArrow.At.same-arrow k
      (Count.labels (suc k) (Count.advance k A.B.pool)) a b

    target-arrow : U.TargetArrow
    target-arrow a b total below = TargetArrow.At.same-arrow
      (typ B) (Path.At.Fiber B) D k a b pages total below

    lower-square : U.LowerSquare
    lower-square p q strict bound = Lower.At.lower-square m positive Q k pages p q strict bound

    module Result = U.FromArrows source-arrow target-arrow lower-square

  upper-square : (p q : ℕ) (total : p + q ≤ guard D)
    (x : fst (G.incoming k (M.page k) p q))
    → fst (Phi.map p q) (fst (G.Differential.up (M.differential k p q)) x)
      ≡ fst (G.Differential.up (P.Step.differential k p q pages total))
        (fst (G.incoming-map k Phi.map p q) x)
  upper-square = Result.upper-square
