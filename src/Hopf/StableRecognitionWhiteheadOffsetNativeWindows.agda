{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetNativeWindows where

-- The finite offset map on an actual native three-term differential
-- window. Both chain squares and the quotient action are the actual
-- constructed maps, rather than consequences of a group isomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Finite
import Hopf.StableRecognitionIndexedCoupleMap as IndexedMap
import Hopf.StableRecognitionIndexedCoupleEquivalence as IndexedEquivalence
import Hopf.StableRecognitionIndexedShiftWindowFinite as Shift
import Hopf.StableRecognitionWindowMapComposition as Composition

module At (B : Type) (F : B → Type) (amount M s a k : ℕ) where
  private
    module S = Pages.Sections B F M
    module T = Pages.Sections B F (height amount M)
    f = Finite.Sections.map B F amount M s
    e = Finite.Sections.map-equivalence B F amount M s
    first = IndexedMap.OnMap.Next.window-map f a k
    second = Shift.At.map (T.page s) amount a k

    first-equivalence : Composition.IsEquivalence first
    first-equivalence .Composition.IsEquivalence.upper = IndexedEquivalence.IsEquivalence.E e a (suc (suc k))
    first-equivalence .Composition.IsEquivalence.center = IndexedEquivalence.IsEquivalence.E e (suc (s + a)) (suc k)
    first-equivalence .Composition.IsEquivalence.lower = IndexedEquivalence.IsEquivalence.E e (suc (s + suc (s + a))) k

  map : WindowMap (S.window s a k) (T.window s (height amount a) (height amount k))
  map = Composition.compose first second

  equivalence : Composition.IsEquivalence map
  equivalence = Composition.compose-equivalence first second first-equivalence
    (Shift.At.equivalence (T.page s) amount a k)

  next-page-equivalence : LeftModuleEquiv (S.E (suc s) a k)
    (T.E (suc s) (height amount a) (height amount k))
  next-page-equivalence = Composition.homology-equivalence map equivalence

  private
    module H = InducedWindow map

  on-native-cycle : (x : H.HW.Cycles.H₁)
    → fst (fst next-page-equivalence) (H.HW.cycle-class x)
      ≡ H.HV.cycle-class (fst H.cycle-map x)
  on-native-cycle x = refl
