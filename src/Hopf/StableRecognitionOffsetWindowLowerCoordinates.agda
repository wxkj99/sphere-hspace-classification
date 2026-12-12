{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetWindowLowerCoordinates where

-- The decision-selected lower coordinate is compared with the actual
-- positive native coordinate, including its inverse.  This is also the
-- coordinate used by the specified due differential.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionGridOutgoingCoordinates as Outgoing

module At (B : Type) (F : B → Type) (M s p q : ℕ)
  (c : Coordinates M (suc s) p q) (b : ℕ) (row : b + suc s ≡ q) where
  private
    module P = Grid.At B F M
    module W = P.Step s p q c
    module Pos = Positive.Over Integral.ℤRing
    module Out = Outgoing.Over Integral.ℤRing

  positive = Pos.outgoing s (P.page s) p q (b , row)
  native = P.coordinate (Coordinates.outgoing c b row)

  forward : (x : fst (P.page s (p + suc (suc s)) b))
    → fst (LinearIso.forward W.lower-coordinate) (fst (LinearIso.backward positive) x)
      ≡ fst (LinearIso.forward native) x
  forward x = sym (Out.to-positive s (P.page s) p q (Window.lower W.native)
      (λ b row → LinearIso.forward (P.coordinate (Coordinates.outgoing c b row)))
      zeroHom (b , row) (fst (LinearIso.backward positive) x))
    ∙ cong (fst (LinearIso.forward native)) (LinearIso.section positive x)

  backward : (z : fst (Window.lower W.native))
    → fst (LinearIso.backward W.lower-coordinate) z
      ≡ fst (LinearIso.backward positive) (fst (LinearIso.backward native) z)
  backward z = sym (LinearIso.retract positive _)
    ∙ cong (fst (LinearIso.backward positive))
      (Pos.outgoing-from-positive s (P.page s) p q (Window.lower W.native)
        (λ b row → LinearIso.backward (P.coordinate (Coordinates.outgoing c b row)))
        zeroHom (b , row) z)

  actual-to-lower : (x : fst (P.page s (p + suc (suc s)) b))
    → fst (LinearIso.backward W.lower-coordinate) (fst (LinearIso.forward native) x)
      ≡ fst (LinearIso.backward positive) x
  actual-to-lower x = backward (fst (LinearIso.forward native) x)
    ∙ cong (fst (LinearIso.backward positive)) (LinearIso.retract native x)
