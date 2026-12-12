{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPhysicalProductCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedTowerPages as Tower
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical
import Hopf.StableRecognitionOffsetCoordinates as Offset
import Hopf.StableRecognitionSetLinearCoordinates as Paths

module At (B : Type) (F : B → Type) (M s : ℕ) where
  private
    module T = Tower.Sections B F M
    module P = Physical.Sections B F
    module C = Paths.On {R = Integral.ℤRing} (isSet× isSetℕ isSetℕ)
      (λ (i : ℕ × ℕ) → T.E s (fst i) (snd i))

    selected-path : ∀ {p q} (c : Coordinates M s p q)
      → Path (ℕ × ℕ) (Offset.stage-index M s p q , Offset.loop-index M s p q)
        (Coordinates.a c , Coordinates.k c)
    selected-path c i = Offset.selected-a c i , Offset.selected-k c i

  triangle : ∀ {p q} (c d : Coordinates M s p q)
    (stage : Coordinates.a c ≡ Coordinates.a d) (degree : Coordinates.k c ≡ Coordinates.k d)
    (x : fst (T.E s (Coordinates.a c) (Coordinates.k c)))
    → fst (LinearIso.backward (P.coordinate d))
        (fst (LinearIso.forward (path-iso (cong₂ (T.E s) stage degree))) x)
      ≡ fst (LinearIso.backward (P.coordinate c)) x
  triangle c d stage degree x = C.triangle (selected-path c) (selected-path d)
    (λ i → stage i , degree i) x
