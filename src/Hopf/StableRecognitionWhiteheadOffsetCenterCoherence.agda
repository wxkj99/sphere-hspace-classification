{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetCenterCoherence where

-- The selected physical WindowMap uses the same central page map as
-- the independently named physical offset equivalence. This closes
-- the ambiguity between the two coordinate wrappers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionSetLinearCoordinates as SetCoordinate
import Hopf.StableRecognitionOffsetCoordinates as Coordinate
import Hopf.StableRecognitionDerivedCoordinates as Original
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetGridWindows as GridMap
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Finite
import Hopf.StableRecognitionIndexedCoupleMap as IndexedMap
import Hopf.StableRecognitionIndexedShiftWindowCoordinates as ShiftCoordinate

module AtCoordinates (B : Type) (F : B → Type) (M s p q : ℕ) where
  private
    module P = Pages.Sections B F M
    module E = SetCoordinate.On (isSet× isSetℕ isSetℕ) (λ v → P.E s (fst v) (snd v))
    selected : (c : Coordinates M s p q)
      → (Coordinate.stage-index M s p q , Coordinate.loop-index M s p q)
        ≡ (Coordinates.a c , Coordinates.k c)
    selected c i = Coordinate.selected-a c i , Coordinate.selected-k c i

  triangle : (c d : Coordinates M s p q)
    (path : (Coordinates.a c , Coordinates.k c) ≡ (Coordinates.a d , Coordinates.k d))
    (x : fst (P.E s (Coordinates.a c) (Coordinates.k c)))
    → fst (LinearIso.backward (Physical.Sections.coordinate B F d)) (E.forward path x)
      ≡ fst (LinearIso.backward (Physical.Sections.coordinate B F c)) x
  triangle c d path x = E.triangle (selected c) (selected d) path x

module At (B : Type) (F : B → Type) (amount M s p q : ℕ) (c : Coordinates M (suc s) p q) where
  private
    a = Coordinates.a c
    k = Coordinates.k c
    module S = Grid.At.Step B F M s p q c
    module T = Grid.At.Step B F (height amount M) s p q (Coordinate.shift-height amount c)
    module High = Pages.Sections B F (height amount M)
    module Shift = ShiftCoordinate.At (High.page s)
    module G = GridMap.At B F amount M s p q c
    f = Finite.Sections.map B F amount M s

  center-value : (x : fst (Physical.Sections.page B F M s p q))
    → fst (WindowMap.center-map G.map) x
      ≡ fst (fst (Physical.Sections.height-equivalence B F amount (Original.center c))) x
  center-value x = cong (fst (LinearIso.backward T.center-coordinate))
    (Shift.center-value amount a k
      (fst (IndexedMap.IndexedMap.E-map f (suc (s + a)) (suc k))
        (fst (LinearIso.forward S.center-coordinate) x)))
    ∙ AtCoordinates.triangle B F (height amount M) s p q
        (Coordinate.shift-height amount (Original.center c))
        (Original.center (Coordinate.shift-height amount c)) (Shift.center-index amount a k)
        (fst (fst (Finite.Sections.E-equivalence B F amount M s (suc (s + a)) (suc k)))
          (fst (LinearIso.forward S.center-coordinate) x))
