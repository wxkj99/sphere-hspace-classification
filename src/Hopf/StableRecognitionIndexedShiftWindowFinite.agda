{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedShiftWindowFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Ring
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates using (path-iso)
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionMappingCoefficients using (height)
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedShiftWindow as Step
import Hopf.StableRecognitionIndexedShiftFinite as Shift
import Hopf.StableRecognitionWindowMapComposition as Composition

module One {ℓ : Level} {R : Ring ℓ} {s} (C : IndexedCouple R s) (a k : ℕ) where
  private
    module C = IndexedCouple C
    module S = Step.At C

  equivalence : Composition.IsEquivalence (S.Next.window-map a k)
  equivalence .Composition.IsEquivalence.upper = snd (idEquiv _)
  equivalence .Composition.IsEquivalence.center = snd (fst (linear-equivalence
    (path-iso (cong (λ a → C.E a (suc (suc k))) (S.pV a)))))
  equivalence .Composition.IsEquivalence.lower = snd (fst (linear-equivalence
    (path-iso (cong (λ a → C.E a (suc k)) (S.pW a)))))

module At {ℓ : Level} {R : Ring ℓ} {s} (C : IndexedCouple R s) where
  map : (amount a k : ℕ) → WindowMap (Indexed.At.window (Shift.repeat amount C) a k)
    (Indexed.At.window C (height amount a) (height amount k))
  map zero a k = Composition.identity (Indexed.At.window C a k)
  map (suc amount) a k = Composition.compose (Step.At.Next.window-map (Shift.repeat amount C) a k)
    (map amount (suc a) (suc k))

  equivalence : (amount a k : ℕ) → Composition.IsEquivalence (map amount a k)
  equivalence zero a k = Composition.identity-equivalence (Indexed.At.window C a k)
  equivalence (suc amount) a k = Composition.compose-equivalence (Step.At.Next.window-map (Shift.repeat amount C) a k)
    (map amount (suc a) (suc k)) (One.equivalence (Shift.repeat amount C) a k)
    (equivalence amount (suc a) (suc k))
