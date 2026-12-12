{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelFiniteRecognition where

-- Final assembly for the SAME actual finite-product evaluation Phi.
-- Once its actual PageSteps and its initial product formula are given,
-- kernel gluing, the finite sequence, positive terminal convergence,
-- retention of the zero cell and the original chi triangle are supplied
-- here.  The two concrete construction inputs remain explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.StableRecognition using (χ)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionDerivedFinitePages as Geometric
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelProductInitial as Initial
import Hopf.StableRecognitionBorelGeometricKernelLinks as Links
import Hopf.StableRecognitionBoundedComparisonPages as Assemble
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonReverse as Reverse
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded
import Hopf.StableRecognitionFiniteComparisonZero as Zero
import Hopf.StableRecognitionFiniteModelConvergence as Convergence

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    D = suc Q
    Base = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module M = Model.Model A.B.pool
    module E = Geometric.At (typ Base) (Path.At.Fiber Base) D
    module G = Grid.FiniteGrid Integral.ℤRing
    module V = Reverse.Reverse Integral.ℤRing
    module B = Bounded.Bounded Integral.ℤRing
    module Z = Zero.Over Integral.ℤRing
    module End = Convergence.At m positive Q

  comparison : (s : ℕ) → s ≤ guard D → G.Comparison
  comparison = Actual.At.comparison m positive Q

  collar : D ≤ guard D
  collar = ≤-suc (≤-suc ≤-refl)

  PageSteps : Type
  PageSteps = (s : ℕ) (finish : suc s ≤ guard D)
    → G.PageStep D s (comparison s (<-weaken finish))
        (comparison (suc s) finish)

  module WithPageSteps (steps : PageSteps)
    (source-choice : (s : ℕ) (finish : suc s ≤ guard D)
      (p q : ℕ) (total : p + q ≤ D) (height : q < D)
      → G.CellStep.source-differential (steps s finish p q total height)
        ≡ M.differential s p q)
    (target-choice : (s : ℕ) (finish : suc s ≤ guard D)
      (p q : ℕ) (total : p + q ≤ D) (height : q < D)
      → G.CellStep.target-differential (steps s finish p q total height)
        ≡ E.Step.differential s p q finish (≤-trans total collar)) where
    private
      module Family = Assemble.Over Integral.ℤRing D (guard D) comparison

      data-at : (s : ℕ) (finish : suc s ≤ guard D)
        → Family.StepData s (<-weaken finish) finish
      data-at s finish = steps s finish ,
        Links.At.FromStep.links (typ Base) (Path.At.Fiber Base) D s finish
          A.B.pool
          (Actual.At.map m positive Q s (<-weaken finish))
          (Actual.At.map m positive Q (suc s) finish)
          (steps s finish) (source-choice s finish) (target-choice s finish)

      module Chain = Family.FromSteps data-at

    pages : G.Pages D zero (comparison zero zero-≤) D
    pages = Chain.initial-pages D collar

    terminal : V.terminal pages ≡ comparison D collar
    terminal = Chain.initial-terminal D collar

    coherent : (k : ℕ) (bound : suc k ≤ D) → V.CoherentAtBottom k bound pages
    coherent = Chain.initial-coherent D collar

    terminal-positive : (p q : ℕ) → p + q ≤ D → zero < p + q
      → isEquiv (fst (G.Comparison.map (V.terminal pages) p q))
    terminal-positive p q total nonzero = subst
      (λ C → isEquiv (fst (G.Comparison.map C p q))) (sym terminal)
      (End.positive-equivalence p q total nonzero
        (fst (Actual.At.map m positive Q D collar p q)))

    module FromInitial
      (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q))
      (formula : Initial.At.ProductFormula m positive Q recognized
        (Actual.At.products m positive Q zero zero-≤)) where
      private
        module I = Initial.At.WithInitialProduct m positive Q recognized
          (Actual.At.products m positive Q zero zero-≤) formula

      bottom-through : B.BottomThrough D (comparison zero zero-≤)
      bottom-through = Z.bounded zero-<suc pages I.initial-coordinates
        I.zero-equivalence terminal-positive coherent

      recognition : (p : ℕ) → p ≤ suc Q → isEquiv (χ (suc m) p)
      recognition p bound = I.Bottom.recognition p bound (bottom-through p bound)
