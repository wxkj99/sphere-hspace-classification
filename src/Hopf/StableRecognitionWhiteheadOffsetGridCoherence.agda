{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetGridCoherence where

-- Every component of the local physical WindowMap is the corresponding
-- value of the single global offset grid map, including both neighbors.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionOffsetCoordinates as Coordinate
import Hopf.StableRecognitionDerivedCoordinates as Original
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetGridWindows as GridWindow
import Hopf.StableRecognitionWhiteheadOffsetNativeWindows as Native
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Finite
import Hopf.StableRecognitionIndexedCoupleMap as IndexedMap
import Hopf.StableRecognitionIndexedShiftWindowCoordinates as ShiftCoordinate
import Hopf.StableRecognitionWhiteheadOffsetCenterCoherence as Center
import Hopf.StableRecognitionWhiteheadOffsetGridMap as Global
import Hopf.StableRecognitionBoundaryMapComparison as Boundary

module At (B : Type) (F : B → Type) (amount M s p q : ℕ) (c : Coordinates M (suc s) p q) where
  private
    a = Coordinates.a c
    k = Coordinates.k c
    shifted = Coordinate.shift-height amount c
    module S = Grid.At.Step B F M s p q c
    module T = Grid.At.Step B F (height amount M) s p q shifted
    module High = Pages.Sections B F (height amount M)
    module Shift = ShiftCoordinate.At (High.page s)
    module Local = GridWindow.At B F amount M s p q c
    module N = Native.At B F amount M s a k
    module G = Global.At B F amount M
    f = Finite.Sections.map B F amount M s
    source = Grid.At.page B F M s
    target = Grid.At.page B F (height amount M) s

  positive-upper : (b : ℕ) (position : b + suc (suc s) ≡ p)
    (x : fst (source b (q + suc s)))
    → fst (LinearIso.backward (Physical.Sections.coordinate B F (Original.incoming shifted b position)))
        (fst (WindowMap.upper-map N.map)
          (fst (LinearIso.forward (Physical.Sections.coordinate B F (Original.incoming c b position))) x))
      ≡ fst (G.map s b (q + suc s)) x
  positive-upper b position x = cong
    (fst (LinearIso.backward (Physical.Sections.coordinate B F (Original.incoming shifted b position))))
    (Shift.upper-value amount a k
      (fst (IndexedMap.IndexedMap.E-map f a (suc (suc k)))
        (fst (LinearIso.forward (Physical.Sections.coordinate B F (Original.incoming c b position))) x)))
    ∙ Center.AtCoordinates.triangle B F (height amount M) s b (q + suc s)
        (Coordinate.shift-height amount (Original.incoming c b position))
        (Original.incoming shifted b position) (Shift.upper-index amount a k)
        (fst (fst (Finite.Sections.E-equivalence B F amount M s a (suc (suc k))))
          (fst (LinearIso.forward (Physical.Sections.coordinate B F (Original.incoming c b position))) x))
    ∙ sym (G.value (Original.incoming c b position) x)

  positive-lower : (b : ℕ) (position : b + suc s ≡ q)
    (x : fst (source (p + suc (suc s)) b))
    → fst (LinearIso.backward (Physical.Sections.coordinate B F (Original.outgoing shifted b position)))
        (fst (WindowMap.lower-map N.map)
          (fst (LinearIso.forward (Physical.Sections.coordinate B F (Original.outgoing c b position))) x))
      ≡ fst (G.map s (p + suc (suc s)) b) x
  positive-lower b position x = cong
    (fst (LinearIso.backward (Physical.Sections.coordinate B F (Original.outgoing shifted b position))))
    (Shift.lower-value amount a k
      (fst (IndexedMap.IndexedMap.E-map f (suc (s + suc (s + a))) k)
        (fst (LinearIso.forward (Physical.Sections.coordinate B F (Original.outgoing c b position))) x)))
    ∙ Center.AtCoordinates.triangle B F (height amount M) s (p + suc (suc s)) b
        (Coordinate.shift-height amount (Original.outgoing c b position))
        (Original.outgoing shifted b position) (Shift.lower-index amount a k)
        (fst (fst (Finite.Sections.E-equivalence B F amount M s (suc (s + suc (s + a))) k))
          (fst (LinearIso.forward (Physical.Sections.coordinate B F (Original.outgoing c b position))) x))
    ∙ sym (G.value (Original.outgoing c b position) x)

  upper-value : (x : fst (Grid.G.incoming s source p q))
    → fst (WindowMap.upper-map Local.map) x ≡ fst (Grid.G.incoming-map s (G.map s) p q) x
  upper-value = Boundary.Over.incoming Integral.ℤRing s source target p q
    (Window.upper S.native) (Window.upper T.native)
    (λ b position → LinearIso.forward (Physical.Sections.coordinate B F (Original.incoming c b position)))
    (λ b position → LinearIso.backward (Physical.Sections.coordinate B F (Original.incoming shifted b position)))
    zeroHom zeroHom (WindowMap.upper-map N.map) (G.map s) positive-upper

  center-value : (x : fst (source p q))
    → fst (WindowMap.center-map Local.map) x ≡ fst (G.map s p q) x
  center-value x = Center.At.center-value B F amount M s p q c x
    ∙ sym (G.value (Original.center c) x)

  lower-value : (x : fst (Grid.G.outgoing s source p q))
    → fst (WindowMap.lower-map Local.map) x ≡ fst (Grid.G.outgoing-map s (G.map s) p q) x
  lower-value = Boundary.Over.outgoing Integral.ℤRing s source target p q
    (Window.lower S.native) (Window.lower T.native)
    (λ b position → LinearIso.forward (Physical.Sections.coordinate B F (Original.outgoing c b position)))
    (λ b position → LinearIso.backward (Physical.Sections.coordinate B F (Original.outgoing shifted b position)))
    zeroHom zeroHom (WindowMap.lower-map N.map) (G.map s) positive-lower
