{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualNextSquare where

-- The exact quotient square for the SAME actual Phi family.  The unit
-- law is now the unconditional actual all-page theorem.  This consumes
-- the WindowMap assembled from the actual differential squares.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionDerivedExponentTwo using (ExponentTwo)
open import Hopf.StableRecognitionDerivedIndices using (guard; offset)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedTowerExponentTwo as Characteristic
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelRepresentatives as Representatives
import Hopf.StableRecognitionBorelRemainingTermNext as Remaining
import Hopf.StableRecognitionBorelActualPageUnit as Units
import Hopf.StableRecognitionBorelComparisonAssembly as Assembly
import Hopf.StableRecognitionBorelPageExtension as Extension

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) (p q : ℕ) (total : p + q ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module M = Model.Model A.B.pool
    module R = Representatives.Step A.B.pool k p q
    module Current = Actual.At m positive Q k (<-weaken pages)
    module Next = Actual.At m positive Q (suc k) pages
    module N = Next.Cell p q total
    module W = P.Step k p q pages total
    module Unit = Units.At m positive D
    module Retained = Remaining.At m positive Q k pages
    module Ready = Retained.WithUnit (Unit.left-unit (suc k) pages)
    module Cell = Ready.Cell p q total
    module Comparison = Assembly.ModelStep A.B.pool k p q

    two : ExponentTwo (P.page (suc k) p q)
    two = Characteristic.Sections.all-pages (typ B) (Path.At.Fiber B) (offset D) (suc k)
      (Coordinates.stage-index D (suc k) p q) (Coordinates.loop-index D (suc k) p q)

  module WithWindowMap (f : WindowMap R.C.actual-window W.Concrete.actual-window)
    (center : (v : fst (M.page k p q))
      → fst (WindowMap.center-map f) v ≡ fst (Current.map p q) v) where
    private
      module Represented = Cell.WithWindowMap f center
      module Result = Comparison.Into W.Concrete.actual-window (P.page (suc k) p q)
        W.next-page-equivalence f two N.value Represented.on-representative
      module F = InducedWindow f

      evaluation : (v : fst (M.page (suc k) p q)) → fst Result.map v ≡ fst N.map v
      evaluation = Extension.linear-ext Result.map N.map
        (λ b → Result.on-single b ∙ sym (N.on-single b))

    next-square : (z : Homology.H R.C.actual-window)
      → fst (Next.map p q) (fst (fst (M.Step.next-page-equivalence k p q)) z)
        ≡ fst (fst W.next-page-equivalence) (fst F.homology-map z)
    next-square z = cong (λ h → fst h (fst (fst (M.Step.next-page-equivalence k p q)) z))
        (Next.map-bounded p q total)
      ∙ sym (evaluation (fst (fst (M.Step.next-page-equivalence k p q)) z))
      ∙ Result.next-square z
