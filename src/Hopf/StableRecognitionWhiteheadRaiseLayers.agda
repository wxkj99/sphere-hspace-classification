{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseLayers where

-- The actual adjacent layer equivalence under one pointwise Whitehead
-- raise.  Its group coordinate is exactly the same two-stage LES/loop
-- construction used in the actual initial-couple offset map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; compGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; πIso)
import Cubical.Homotopy.Group.LES as LES
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLooping as Looping
import Hopf.StableRecognitionPointedLESEquivalence as Square
import Hopf.StableRecognitionLoopLESCoordinates as Loop
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionWhiteheadRaiseProjection as Projection
import Hopf.StableRecognitionFiberNaturality as Compose

module At (A : Type) (M a : ℕ) where
  private
    module R = Looping.MappingTower A M

  source : R.S.space∙ (suc a) →∙ R.S.space∙ a
  source = R.S.transition∙ a

  target : R.T.space∙ (suc (suc a)) →∙ R.T.space∙ (suc a)
  target = R.T.transition∙ (suc a)

  private
    module D = Loop.At target
    square : Square.Coordinates source (Ω→ target) (R.raise (suc a)) (R.raise a)
    square = Square.equivalence-square (R.raise (suc a)) (R.raise a)
      source (Ω→ target) (R.transition-natural a)

  layer-raise : fiber∙ source ≃∙ Ω (fiber∙ target)
  layer-raise = compEquiv∙ (Square.Coordinates.fiber-coordinate square) D.fiber-coordinate

  coordinate : (n : ℕ) → GroupIso (πGr n (fiber∙ source)) (πGr (suc n) (fiber∙ target))
  coordinate n = compGroupIso
    (GroupEquiv→GroupIso (πIso (Square.Coordinates.fiber-coordinate square) n))
    (D.layer-coordinate n)

  value : (n : ℕ) (x : π (suc n) (fiber∙ source))
    → Iso.fun (fst (coordinate n)) x
      ≡ Iso.fun (fst (Reassociate.group-coordinate n (fiber∙ target)))
          (fst (πHom n (≃∙map layer-raise)) x)
  value n x = cong (Iso.fun (fst (Reassociate.group-coordinate n (fiber∙ target))))
    (sym (Compose.π-compose n D.fiber-map
      (≃∙map (Square.Coordinates.fiber-coordinate square)) x))

  boundary-square : (n : ℕ) (x : π (suc (suc n)) (R.S.space∙ a))
    → Iso.fun (fst (coordinate n)) (fst (LES.πLES.B→fib source n) x)
      ≡ fst (LES.πLES.B→fib target (suc n))
          (Projection.MappingAt.cover-coordinate A M a (suc n) x)
  boundary-square n x = cong (Iso.fun (fst (D.layer-coordinate n)))
      (Square.Coordinates.boundary-square square n x)
    ∙ D.boundary-square n _
