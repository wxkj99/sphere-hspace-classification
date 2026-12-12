{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShiftIteration where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple; iterate)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap; derive-map)
import Hopf.StableRecognitionIndexedInitialShift as Initial
import Hopf.StableRecognitionIndexedShift as Shift
import Hopf.StableRecognitionIndexedShiftDerived as Derived
import Hopf.StableRecognitionIndexedMapComposition as Composition
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences

module At {ℓ : Level} {R : Ring ℓ} (C : IndexedCouple R zero) where
  map : (s : ℕ) → IndexedMap (iterate s (Initial.step C)) (Shift.shift (iterate s C))
  map zero = Shift.InitialComparison.map C
  map (suc s) = Composition.compose (derive-map (map s)) (Derived.At.map (iterate s C))

  equivalence : (s : ℕ) → Equivalences.IsEquivalence (map s)
  equivalence zero = Shift.InitialComparison.equivalence C
  equivalence (suc s) = Composition.equivalence (derive-map (map s)) (Derived.At.map (iterate s C))
    (Equivalences.derive-equivalence (map s) (equivalence s)) (Derived.At.equivalence (iterate s C))
