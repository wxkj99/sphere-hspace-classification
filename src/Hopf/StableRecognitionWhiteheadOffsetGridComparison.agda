{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetGridComparison where

-- One global physical comparison family, with actual CellSteps and
-- actual quotient/next squares. Every component is the specified
-- finite offset map; no separate choice of a local center map remains.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Tactics.NatSolver
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates; offset; guard)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionOffsetCoordinates as Coordinate
import Hopf.StableRecognitionDerivedCoordinates as Original
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetGridWindows as LocalAPI
import Hopf.StableRecognitionWhiteheadOffsetGridMap as Global
import Hopf.StableRecognitionWhiteheadOffsetGridCoherence as Coherence
import Hopf.StableRecognitionWhiteheadOffsetNativeWindows as Native
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Finite
import Hopf.StableRecognitionWhiteheadOffsetNextCoherence as Next

module At (B : Type) (F : B → Type) (amount M s p q : ℕ) (c : Coordinates M (suc s) p q) where
  private
    a = Coordinates.a c
    k = Coordinates.k c
    module S = Grid.At.Step B F M s p q c
    module T = Grid.At.Step B F (height amount M) s p q (Coordinate.shift-height amount c)
    module L = LocalAPI.At B F amount M s p q c
    module C = Coherence.At B F amount M s p q c
    module G = Global.At B F amount M
    module N = Native.At B F amount M s a k

  window-map : WindowMap S.Concrete.actual-window T.Concrete.actual-window
  window-map .WindowMap.upper-map = Grid.G.incoming-map s (G.map s) p q
  window-map .WindowMap.center-map = G.map s p q
  window-map .WindowMap.lower-map = Grid.G.outgoing-map s (G.map s) p q
  window-map .WindowMap.upper-square x = sym (C.center-value (fst (Window.up S.Concrete.actual-window) x))
    ∙ WindowMap.upper-square L.map x
    ∙ cong (fst (Window.up T.Concrete.actual-window)) (C.upper-value x)
  window-map .WindowMap.lower-square x = sym (C.lower-value (fst (Window.down S.Concrete.actual-window) x))
    ∙ WindowMap.lower-square L.map x
    ∙ cong (fst (Window.down T.Concrete.actual-window)) (C.center-value x)

  private
    module H = InducedWindow window-map
    module NH = InducedWindow N.map

    native-square : (x : H.HW.H)
      → fst T.Concrete.Forward.homology-map (fst H.homology-map x)
        ≡ fst NH.homology-map (fst S.Concrete.Forward.homology-map x)
    native-square = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong NH.HV.cycle-class (NH.HV.Cycles.cycle-path
        (cong (fst (LinearIso.forward T.center-coordinate)) (sym (C.center-value (fst x)))
          ∙ LinearIso.section T.center-coordinate
              (fst (WindowMap.center-map N.map)
                (fst (LinearIso.forward S.center-coordinate) (fst x))))))

  source-next : LeftModuleEquiv H.HW.H-module (Grid.At.page B F M (suc s) p q)
  source-next = linear-equivalence S.next-page-coordinates

  target-next : LeftModuleEquiv H.HV.H-module (Grid.At.page B F (height amount M) (suc s) p q)
  target-next = linear-equivalence T.next-page-coordinates

  next-square : (x : H.HW.H)
    → fst (G.map (suc s) p q) (fst (fst source-next) x)
      ≡ fst (fst target-next) (fst H.homology-map x)
  next-square x = G.value c (fst (fst source-next) x)
    ∙ cong (λ z → fst (LinearIso.backward T.next-coordinate)
        (fst (fst (Finite.Sections.E-equivalence B F amount M (suc s) a k)) z))
        (LinearIso.section S.next-coordinate (fst S.Concrete.Forward.homology-map x))
    ∙ cong (fst (LinearIso.backward T.next-coordinate))
        (Next.Sections.next-value B F amount M s a k (fst S.Concrete.Forward.homology-map x))
    ∙ cong (fst (LinearIso.backward T.next-coordinate)) (sym (native-square x))

  step : Grid.G.CellStep s p q (G.comparison s) (G.comparison (suc s))
  step .Grid.G.CellStep.source-differential = S.differential
  step .Grid.G.CellStep.target-differential = T.differential
  step .Grid.G.CellStep.upper-square = WindowMap.upper-square window-map
  step .Grid.G.CellStep.lower-square = WindowMap.lower-square window-map
  step .Grid.G.CellStep.source-next = source-next
  step .Grid.G.CellStep.target-next = target-next
  step .Grid.G.CellStep.next-square = next-square

module FiniteWindow (B : Type) (F : B → Type) (amount D : ℕ) where
  private
    module G = Global.At B F amount (offset D)

  comparison : ℕ → Grid.G.Comparison
  comparison = G.comparison

  page-step : (s : ℕ) → suc s ≤ guard D
    → Grid.G.PageStep D s (comparison s) (comparison (suc s))
  page-step s pages p q total fiber-height = At.step B F amount (offset D) s p q
    (Original.selected D (suc s) p q pages (≤-trans total (2 , refl)))

  private
    current-bound : (s n : ℕ) → suc s ≤ s + suc n
    current-bound s n = n , solveℕ!

  pages : (s n : ℕ) → s + n ≤ guard D → Grid.G.Pages D s (comparison s) n
  pages s zero bound = Grid.G.done
  pages s (suc n) bound = Grid.G.next
    (page-step s (≤-trans (current-bound s n) bound))
    (pages (suc s) n (subst (_≤ guard D) (+-suc s n) bound))

  all-pages : Grid.G.Pages D zero (comparison zero) (guard D)
  all-pages = pages zero (guard D) ≤-refl
