{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetGridWindows where

-- Actual finite offset comparison on the selected physical window.
-- It commutes with both true grid arrows and induces a true quotient
-- map between next pages.  No multiplicative compatibility is asserted.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates using (inverse)
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionIndexedShiftFinite using (compose-equiv)
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionOffsetCoordinates as Coordinates
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetNativeWindows as Native
import Hopf.StableRecognitionWindowMapComposition as Composition

module At (B : Type) (F : B → Type) (amount M s p q : ℕ) (c : Coordinates M (suc s) p q) where
  private
    module S = Grid.At.Step B F M s p q c
    module T = Grid.At.Step B F (height amount M) s p q (Coordinates.shift-height amount c)
    module N = Native.At B F amount M s (Coordinates.a c) (Coordinates.k c)

    source-equivalence : Composition.IsEquivalence S.Concrete.to-native
    source-equivalence .Composition.IsEquivalence.upper = snd (fst (linear-equivalence S.upper-coordinate))
    source-equivalence .Composition.IsEquivalence.center = snd (fst (linear-equivalence S.center-coordinate))
    source-equivalence .Composition.IsEquivalence.lower = snd (fst (linear-equivalence S.lower-coordinate))

    target-equivalence : Composition.IsEquivalence T.Concrete.from-native
    target-equivalence .Composition.IsEquivalence.upper = snd (fst (linear-equivalence (inverse T.upper-coordinate)))
    target-equivalence .Composition.IsEquivalence.center = snd (fst (linear-equivalence (inverse T.center-coordinate)))
    target-equivalence .Composition.IsEquivalence.lower = snd (fst (linear-equivalence (inverse T.lower-coordinate)))

    first = Composition.compose S.Concrete.to-native N.map
    first-equivalence = Composition.compose-equivalence S.Concrete.to-native N.map source-equivalence N.equivalence

  source-differential : Grid.G.Differential s (Grid.At.page B F M s) p q
  source-differential = S.differential

  target-differential : Grid.G.Differential s (Grid.At.page B F (height amount M) s) p q
  target-differential = T.differential

  map : WindowMap (Grid.G.Differential.window source-differential) (Grid.G.Differential.window target-differential)
  map = Composition.compose first T.Concrete.from-native

  equivalence : Composition.IsEquivalence map
  equivalence = Composition.compose-equivalence first T.Concrete.from-native first-equivalence target-equivalence

  next-page-equivalence : LeftModuleEquiv (Grid.At.page B F M (suc s) p q)
    (Grid.At.page B F (height amount M) (suc s) p q)
  next-page-equivalence = compose-equiv (linear-equivalence (inverse S.next-page-coordinates))
    (compose-equiv (Composition.homology-equivalence map equivalence) (linear-equivalence T.next-page-coordinates))
