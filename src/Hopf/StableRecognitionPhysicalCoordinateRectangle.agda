{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPhysicalCoordinateRectangle where

-- Both physical and native index paths are retained.  The coherence
-- used here is that of the actual Nat x Nat index set.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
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

    selected : ℕ × ℕ → ℕ × ℕ
    selected (p , q) = Offset.stage-index M s p q , Offset.loop-index M s p q

  rectangle : ∀ {p q r u} (c : Coordinates M s p q) (d : Coordinates M s r u)
    (position : Path (ℕ × ℕ) (p , q) (r , u))
    (stage : Coordinates.a c ≡ Coordinates.a d) (degree : Coordinates.k c ≡ Coordinates.k d)
    (x : fst (P.page M s p q))
    → fst (LinearIso.backward (P.coordinate d))
        (fst (LinearIso.forward (path-iso (cong₂ (T.E s) stage degree)))
          (fst (LinearIso.forward (P.coordinate c)) x))
      ≡ fst (LinearIso.forward (path-iso (cong (λ i → P.page M s (fst i) (snd i)) position))) x
  rectangle c d position stage degree x =
    cong (fst (LinearIso.backward (P.coordinate d)))
      (C.composite (selected-path c) (λ i → stage i , degree i)
        (cong selected position ∙ selected-path d) x
        ∙ sym (C.composite (cong selected position) (selected-path d)
          (cong selected position ∙ selected-path d) x))
    ∙ LinearIso.retract (P.coordinate d) _

  on-native : ∀ {p q r u} (c : Coordinates M s p q) (d : Coordinates M s r u)
    (position : Path (ℕ × ℕ) (p , q) (r , u))
    (stage : Coordinates.a c ≡ Coordinates.a d) (degree : Coordinates.k c ≡ Coordinates.k d)
    (z : fst (T.E s (Coordinates.a c) (Coordinates.k c)))
    → fst (LinearIso.backward (P.coordinate d))
        (fst (LinearIso.forward (path-iso (cong₂ (T.E s) stage degree))) z)
      ≡ fst (LinearIso.forward (path-iso (cong (λ i → P.page M s (fst i) (snd i)) position)))
        (fst (LinearIso.backward (P.coordinate c)) z)
  on-native c d position stage degree z =
    cong (λ x → fst (LinearIso.backward (P.coordinate d))
      (fst (LinearIso.forward (path-iso (cong₂ (T.E s) stage degree))) x))
      (sym (LinearIso.section (P.coordinate c) z))
    ∙ rectangle c d position stage degree _
