{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadFiniteOffsetPages where

-- Finite offset comparison of the actual indexed LES couples and all
-- their actual derived pages.  The recursive comparison is a genuine
-- IndexedMap before its exact additive index coordinates are decoded.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates using (path-iso)
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionIndexedCouple using (IndexedCouple)
open import Hopf.StableRecognitionIndexedCoupleMap using (IndexedMap)
open import Hopf.StableRecognitionMappingCoefficients using (height; height-sum)
open import Hopf.StableRecognitionIntegralModules using (ℤRing)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadOffsetPages as Step
import Hopf.StableRecognitionIndexedShift as Shift
import Hopf.StableRecognitionIndexedShiftFinite as Repeated
import Hopf.StableRecognitionIndexedMapComposition as Composition
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences

module Sections (B : Type) (F : B → Type) where
  private
    page : (M s : ℕ) → IndexedCouple ℤRing s
    page M s = Pages.Sections.page B F M s

  map : (amount M s : ℕ)
    → IndexedMap (page M s) (Repeated.repeat amount (page (height amount M) s))
  map zero M s = Composition.identity (page M s)
  map (suc amount) M s = Composition.compose (Step.Sections.page-map B F M s)
    (Shift.OnMap.shifted-map (map amount (suc M) s))

  map-equivalence : (amount M s : ℕ) → Equivalences.IsEquivalence (map amount M s)
  map-equivalence zero M s = Composition.identity-equivalence (page M s)
  map-equivalence (suc amount) M s = Composition.equivalence (Step.Sections.page-map B F M s)
    (Shift.OnMap.shifted-map (map amount (suc M) s)) (Step.Sections.page-equivalence B F M s)
    (Shift.OnMap.shifted-equivalence (map amount (suc M) s) (map-equivalence amount (suc M) s))

  raw-D : (amount M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.D B F M s a k)
    (IndexedCouple.D (Repeated.repeat amount (page (height amount M) s)) a k)
  fst (raw-D amount M s a k) = fst (IndexedMap.D-map (map amount M s) a k)
    , Equivalences.IsEquivalence.D (map-equivalence amount M s) a k
  snd (raw-D amount M s a k) = snd (IndexedMap.D-map (map amount M s) a k)

  raw-E : (amount M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.E B F M s a k)
    (IndexedCouple.E (Repeated.repeat amount (page (height amount M) s)) a k)
  fst (raw-E amount M s a k) = fst (IndexedMap.E-map (map amount M s) a k)
    , Equivalences.IsEquivalence.E (map-equivalence amount M s) a k
  snd (raw-E amount M s a k) = snd (IndexedMap.E-map (map amount M s) a k)

  D-equivalence : (amount M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.D B F M s a k)
    (Pages.Sections.D B F (height amount M) s (height amount a) (height amount k))
  D-equivalence amount M s a k = Repeated.compose-equiv (raw-D amount M s a k)
    (linear-equivalence (path-iso (Repeated.D-coordinate amount (page (height amount M) s) a k)))

  E-equivalence : (amount M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.E B F M s a k)
    (Pages.Sections.E B F (height amount M) s (height amount a) (height amount k))
  E-equivalence amount M s a k = Repeated.compose-equiv (raw-E amount M s a k)
    (linear-equivalence (path-iso (Repeated.E-coordinate amount (page (height amount M) s) a k)))

  additive-D : (amount M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.D B F M s a k)
    (Pages.Sections.D B F (amount + M) s (amount + a) (amount + k))
  additive-D amount M s a k = Repeated.compose-equiv (D-equivalence amount M s a k)
    (linear-equivalence (path-iso (cong₃ (λ m a k → Pages.Sections.D B F m s a k)
      (height-sum amount M) (height-sum amount a) (height-sum amount k))))

  additive-E : (amount M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.E B F M s a k)
    (Pages.Sections.E B F (amount + M) s (amount + a) (amount + k))
  additive-E amount M s a k = Repeated.compose-equiv (E-equivalence amount M s a k)
    (linear-equivalence (path-iso (cong₃ (λ m a k → Pages.Sections.E B F m s a k)
      (height-sum amount M) (height-sum amount a) (height-sum amount k))))

  double-D : (M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.D B F M s a k)
    (Pages.Sections.D B F (M + M) s (M + a) (M + k))
  double-D M s a k = additive-D M M s a k

  double-E : (M s a k : ℕ) → LeftModuleEquiv (Pages.Sections.E B F M s a k)
    (Pages.Sections.E B F (M + M) s (M + a) (M + k))
  double-E M s a k = additive-E M M s a k
