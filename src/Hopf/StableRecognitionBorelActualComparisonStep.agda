{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualComparisonStep where

-- The actual finite comparison step for the SAME Phi evaluation.
-- Every differential, product, unit and quotient law is constructed;
-- this file takes no geometric comparison hypotheses.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelActualLowerSquare as Lower
import Hopf.StableRecognitionBorelActualUpperSquare as Upper
import Hopf.StableRecognitionBorelActualNextSquare as NextSquare

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module M = Model.Model A.B.pool
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module Current = Actual.At m positive Q k (<-weaken pages)
    module Next = Actual.At m positive Q (suc k) pages
    module U = Upper.At m positive Q k pages
    module G = Grid.FiniteGrid Integral.ℤRing

  collar : D ≤ guard D
  collar = ≤-suc (≤-suc ≤-refl)

  private
    module Cell (p q : ℕ) (total : p + q ≤ D) where
      bound : p + q ≤ guard D
      bound = ≤-trans total collar

      strict : suc (p + q) ≤ guard D
      strict = ≤-suc (suc-≤-suc total)

      module S = M.Step k p q
      module T = P.Step k p q pages bound
      module L = Lower.At m positive Q k pages p q strict
      module N = NextSquare.At m positive Q k pages p q bound

      window-map : WindowMap {R = Integral.ℤRing}
        (G.Differential.window (M.differential k p q)) T.Concrete.actual-window
      window-map .WindowMap.upper-map = G.incoming-map k Current.map p q
      window-map .WindowMap.center-map = Current.map p q
      window-map .WindowMap.lower-map = G.outgoing-map k Current.map p q
      window-map .WindowMap.upper-square = U.upper-square p q bound
      window-map .WindowMap.lower-square = L.lower-square bound

      module Quotient = N.WithWindowMap window-map (λ v → refl)

      result : G.CellStep k p q Current.comparison Next.comparison
      result .G.CellStep.source-differential = M.differential k p q
      result .G.CellStep.target-differential = T.differential
      result .G.CellStep.upper-square = U.upper-square p q bound
      result .G.CellStep.lower-square = L.lower-square bound
      result .G.CellStep.source-next = S.next-page-equivalence
      result .G.CellStep.target-next = T.next-page-equivalence
      result .G.CellStep.next-square = Quotient.next-square

  step : G.PageStep D k Current.comparison Next.comparison
  step p q total height = Cell.result p q total

  source-choice : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
    → G.CellStep.source-differential (step p q total height) ≡ M.differential k p q
  source-choice p q total height = refl

  target-choice : (p q : ℕ) (total : p + q ≤ D) (height : q < D)
    → G.CellStep.target-differential (step p q total height)
      ≡ P.Step.differential k p q pages (≤-trans total collar)
  target-choice p q total height = refl
