{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShiftWindowNaturality where

-- The one-shift window coordinate is natural for every actual indexed
-- couple map. Only the center formula is needed to identify the two
-- induced native quotient maps.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedCoupleMap as Map
import Hopf.StableRecognitionIndexedShift as Shift
import Hopf.StableRecognitionIndexedShiftWindow as Coordinate

module At {ℓ : Level} {R : Ring ℓ} {s : ℕ} {C T : IndexedCouple R s}
  (f : IndexedMap C T) where
  private
    module C = IndexedCouple C
    module T = IndexedCouple T
    module f = IndexedMap f
    module Natural (k : ℕ) = Reindex (λ a → C.E a k) (λ a → T.E a k) (λ a → f.E-map a k)

  center-square : (a k : ℕ)
    (x : fst (Window.center (Indexed.At.window (Shift.shift C) a k)))
    → fst (WindowMap.center-map (Coordinate.At.Next.window-map T a k))
        (fst (WindowMap.center-map (Map.OnMap.Next.window-map (Shift.OnMap.shifted-map f) a k)) x)
      ≡ fst (WindowMap.center-map (Map.OnMap.Next.window-map f (suc a) (suc k)))
        (fst (WindowMap.center-map (Coordinate.At.Next.window-map C a k)) x)
  center-square a k x = sym (Natural.forward-natural (suc (suc k)) (Coordinate.At.pV C a) x)
