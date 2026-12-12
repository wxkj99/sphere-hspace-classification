{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetInitialCouple where

-- One actual increase M -> M+1, with both stage and pi index raised.
-- All three initial-couple squares use the actual pointed LES square
-- and the proven Omega-LES coordinate, including the boundary.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πIso)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose; linear-equivalence)
open import Hopf.StableRecognitionHomotopyCoordinates using (module-of)
open import Hopf.StableRecognitionIntegralModules using (ℤRing)
import Hopf.StableRecognitionBorelIntegralHom as IntegralHom
import Hopf.StableRecognitionWhiteheadLooping as Looping
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionPointedLESEquivalence as Square
import Hopf.StableRecognitionLoopLESCoordinates as Loop
import Hopf.StableRecognitionIndexedInitialShift as Shift
import Hopf.StableRecognitionIndexedCoupleMap as Natural
import Hopf.StableRecognitionIndexedCoupleEquivalence as Equivalences

module Sections (B : Type) (F : B → Type) (M : ℕ) where
  private
    module L = Looping.Sections B F
    module S = Pages.Sections B F M
    module T = Pages.Sections B F (suc M)
    module Decode (a : ℕ) = Loop.At (L.transition∙ (suc M) (suc a))

    square : (a : ℕ) → Square.Coordinates (L.transition∙ M a)
      (Ω→ (L.transition∙ (suc M) (suc a))) (L.raise M (suc a)) (L.raise M a)
    square a = Square.equivalence-square (L.raise M (suc a)) (L.raise M a)
      (L.transition∙ M a) (Ω→ (L.transition∙ (suc M) (suc a))) (L.raise-natural M a)

    middle-D middle-E : (a k : ℕ) → LeftModule ℤRing ℓ-zero
    middle-D a k = module-of k (Ω (L.stage∙ (suc M) (suc a)))
    middle-E a k = module-of k (fiber∙ (Ω→ (L.transition∙ (suc M) (suc a))))

    D-decode : (a k : ℕ) → LinearIso (middle-D a k) (T.D zero (suc a) (suc k))
    D-decode a k = IntegralHom.coordinates (Decode.lower-coordinate a (suc k))

    E-decode : (a k : ℕ) → LinearIso (middle-E a k) (T.E zero (suc a) (suc k))
    E-decode a k = IntegralHom.coordinates (Decode.layer-coordinate a (suc k))

  D-coordinate : (a k : ℕ) → LinearIso (S.D zero a k) (T.D zero (suc a) (suc k))
  D-coordinate a k = compose {B = middle-D a k}
    (IntegralHom.coordinates (GroupEquiv→GroupIso (πIso (L.raise M a) (suc k))))
    (D-decode a k)

  E-coordinate : (a k : ℕ) → LinearIso (S.E zero a k) (T.E zero (suc a) (suc k))
  E-coordinate a k = compose {B = middle-E a k}
    (IntegralHom.coordinates (GroupEquiv→GroupIso
      (πIso (Square.Coordinates.fiber-coordinate (square a)) (suc k))))
    (E-decode a k)

  initial-map : Natural.IndexedMap S.initial (Shift.step T.initial)
  initial-map .Natural.IndexedMap.D-map a k = LinearIso.forward (D-coordinate a k)
  initial-map .Natural.IndexedMap.E-map a k = LinearIso.forward (E-coordinate a k)
  initial-map .Natural.IndexedMap.i-square a k x =
    cong (fst (LinearIso.forward (D-decode a k)))
      (Square.Coordinates.descend-square (square a) (suc k) x)
    ∙ Decode.descend-square a (suc k) _
  initial-map .Natural.IndexedMap.j-square a k x =
    cong (fst (LinearIso.forward (E-decode a k)))
      (Square.Coordinates.boundary-square (square a) (suc k) x)
    ∙ Decode.boundary-square a (suc k) _
  initial-map .Natural.IndexedMap.k-square a k x =
    cong (fst (LinearIso.forward (D-decode (suc a) k)))
      (Square.Coordinates.include-square (square a) (suc k) x)
    ∙ Decode.include-square a (suc k) _

  initial-equivalence : Equivalences.IsEquivalence initial-map
  initial-equivalence .Equivalences.IsEquivalence.D a k = snd (fst (linear-equivalence (D-coordinate a k)))
  initial-equivalence .Equivalences.IsEquivalence.E a k = snd (fst (linear-equivalence (E-coordinate a k)))
