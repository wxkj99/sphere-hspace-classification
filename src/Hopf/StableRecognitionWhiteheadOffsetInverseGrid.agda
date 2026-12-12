{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetInverseGrid where

-- One specified inverse family on the complete physical grid.  On
-- every valid finite window the upper, center and lower maps are all
-- restrictions of this family, and its actual H-map is its next map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (iso; isoToEquiv)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Bott.Algebra.ModuleHomologyWindow
import Cubical.HITs.SetQuotients as SQ
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionFiniteComparison using (equiv-injective)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionOffsetCoordinateDecision as Decision
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDecidableLinearMaps as Choose
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetGridMap as Global
import Hopf.StableRecognitionWhiteheadOffsetGridComparison as Forward
import Hopf.StableRecognitionWindowMapInverse as Inverse
import Hopf.StableRecognitionGridMapInverseLaws as Neighbors

module At (B : Type) (F : B → Type) (amount M : ℕ) where
  private
    module G = Global.At B F amount M
    module N = Neighbors.Over Integral.ℤRing

    bounded : ∀ {s p q} → Coordinates M s p q
      → LeftModuleHom (Grid.At.page B F (height amount M) s p q)
        (Grid.At.page B F M s p q)
    bounded {s} {p} {q} c = Inverse.Linear.inverse (G.map s p q) (G.equivalence c)

  map : (s p q : ℕ) → LeftModuleHom (Grid.At.page B F (height amount M) s p q)
    (Grid.At.page B F M s p q)
  map s p q = Choose.choose (Decision.decide M s p q) bounded zeroHom

  value : ∀ {s p q} (c : Coordinates M s p q)
    (x : fst (Grid.At.page B F (height amount M) s p q))
    → fst (map s p q) x ≡ fst (bounded c) x
  value {s} {p} {q} c x = Choose.on-witness Decision.is-prop
    (Decision.decide M s p q) bounded zeroHom c x

  section : ∀ {s p q} (c : Coordinates M s p q)
    (x : fst (Grid.At.page B F (height amount M) s p q))
    → fst (G.map s p q) (fst (map s p q) x) ≡ x
  section {s} {p} {q} c x = cong (fst (G.map s p q)) (value c x)
    ∙ Inverse.Linear.section (G.map s p q) (G.equivalence c) x

  retract : ∀ {s p q} (c : Coordinates M s p q)
    (x : fst (Grid.At.page B F M s p q))
    → fst (map s p q) (fst (G.map s p q) x) ≡ x
  retract {s} {p} {q} c x = value c (fst (G.map s p q) x)
    ∙ Inverse.Linear.retract (G.map s p q) (G.equivalence c) x

  equivalence : ∀ {s p q} (c : Coordinates M s p q) → isEquiv (fst (map s p q))
  equivalence {s} {p} {q} c = snd (isoToEquiv
    (iso (fst (map s p q)) (fst (G.map s p q)) (retract c) (section c)))

  comparison : ℕ → Grid.G.Comparison
  comparison s .Grid.G.Comparison.source = Grid.At.page B F (height amount M) s
  comparison s .Grid.G.Comparison.target = Grid.At.page B F M s
  comparison s .Grid.G.Comparison.map = map s

  module Step (s p q : ℕ) (c : Coordinates M (suc s) p q) where
    private
      module Low = Grid.At.Step B F M s p q c
      module High = Grid.At.Step B F (height amount M) s p q (Shift.shift-height amount c)
      module P = Forward.At B F amount M s p q c
      module W = Window Low.Concrete.actual-window
      module V = Window High.Concrete.actual-window
      module FH = InducedWindow P.window-map

      upper-section : ∀ x → fst (Grid.G.incoming-map s (G.map s) p q)
          (fst (Grid.G.incoming-map s (map s) p q) x) ≡ x
      upper-section = N.incoming-section s (G.map s) (map s) p q
        (λ a position → section (Coordinates.incoming c a position))

      lower-section : ∀ x → fst (Grid.G.outgoing-map s (G.map s) p q)
          (fst (Grid.G.outgoing-map s (map s) p q) x) ≡ x
      lower-section = N.outgoing-section s (G.map s) (map s) p q
        (λ b position → section (Coordinates.outgoing c b position))

      lower-retract : ∀ x → fst (Grid.G.outgoing-map s (map s) p q)
          (fst (Grid.G.outgoing-map s (G.map s) p q) x) ≡ x
      lower-retract = N.outgoing-retract s (G.map s) (map s) p q
        (λ b position → retract (Coordinates.outgoing c b position))

      lower-injective : ∀ x y → fst (Grid.G.outgoing-map s (G.map s) p q) x
          ≡ fst (Grid.G.outgoing-map s (G.map s) p q) y → x ≡ y
      lower-injective x y h = sym (lower-retract x)
        ∙ cong (fst (Grid.G.outgoing-map s (map s) p q)) h ∙ lower-retract y

    window-map : WindowMap High.Concrete.actual-window Low.Concrete.actual-window
    window-map .WindowMap.upper-map = Grid.G.incoming-map s (map s) p q
    window-map .WindowMap.center-map = map s p q
    window-map .WindowMap.lower-map = Grid.G.outgoing-map s (map s) p q
    window-map .WindowMap.upper-square x = equiv-injective (G.equivalence (Coordinates.center c)) _ _
      (section (Coordinates.center c) (fst V.up x)
        ∙ sym (cong (fst V.up) (upper-section x))
        ∙ sym (WindowMap.upper-square P.window-map
            (fst (Grid.G.incoming-map s (map s) p q) x)))
    window-map .WindowMap.lower-square x = lower-injective _ _
      (lower-section (fst V.down x)
        ∙ sym (cong (fst V.down) (section (Coordinates.center c) x))
        ∙ sym (WindowMap.lower-square P.window-map (fst (map s p q) x)))

    module H = InducedWindow window-map

    homology-section : (x : H.HW.H)
      → fst FH.homology-map (fst H.homology-map x) ≡ x
    homology-section = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong H.HW.cycle-class (H.HW.Cycles.cycle-path
        (section (Coordinates.center c) (fst x))))

    source-next = P.target-next
    target-next = P.source-next

    next-square : (x : H.HW.H)
      → fst (map (suc s) p q) (fst (fst source-next) x)
        ≡ fst (fst target-next) (fst H.homology-map x)
    next-square x = equiv-injective (G.equivalence c) _ _
      (section c (fst (fst source-next) x)
        ∙ sym (P.next-square (fst H.homology-map x)
          ∙ cong (fst (fst source-next)) (homology-section x)))

    step : Grid.G.CellStep s p q (comparison s) (comparison (suc s))
    step .Grid.G.CellStep.source-differential = High.differential
    step .Grid.G.CellStep.target-differential = Low.differential
    step .Grid.G.CellStep.upper-square = WindowMap.upper-square window-map
    step .Grid.G.CellStep.lower-square = WindowMap.lower-square window-map
    step .Grid.G.CellStep.source-next = source-next
    step .Grid.G.CellStep.target-next = target-next
    step .Grid.G.CellStep.next-square = next-square
