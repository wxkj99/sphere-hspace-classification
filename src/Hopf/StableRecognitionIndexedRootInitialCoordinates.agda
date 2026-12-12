{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionIndexedRootInitialCoordinates where

-- Literal initial LES coordinates of every root representative.
-- The original stage is A=a+T_s and the original homotopy index k+s.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices hiding (Coordinates)
import Hopf.StableRecognitionIndexedCouple as Indexed
import Hopf.StableRecognitionIndexedCycleData as Raw
import Hopf.StableRecognitionLinearCoordinateComposition as Move

private
  cycle-source-shape : (s a t : ℕ) → suc (s + a) + t ≡ suc (s + (a + t))
  cycle-source-shape s a t = solveℕ!

  cycle-target-shape : (s a t : ℕ) → suc (s + a) + t ≡ suc (a + (s + t))
  cycle-target-shape s a t = solveℕ!

cycle-source-stage : (s a : ℕ)
  → source-stage s (suc (s + a)) ≡ suc (s + source-stage s a)
cycle-source-stage s a = source-stage-formula s (suc (s + a))
  ∙ cycle-source-shape s a (triangle s)
  ∙ cong (λ t → suc (s + t)) (sym (source-stage-formula s a))

cycle-target-stage : (s a : ℕ)
  → target-stage s (suc (s + a)) ≡ suc (source-stage s a)
cycle-target-stage s a = target-stage-formula s (suc (s + a))
  ∙ cycle-target-shape s a (before s)
  ∙ cong (λ t → suc (a + t)) (sym (triangle-before s))
  ∙ cong suc (sym (source-stage-formula s a))

module Coordinates {ℓ : Level} {R : Ring ℓ} (C : Indexed.IndexedCouple R zero) where
  module D = Raw.Data C
  module Coordinate = Move.Over {R = R}

  middle : (s a k : ℕ) → D.Middle s a k ≡ D.O.E (source-stage s a) (homotopy-index s k)
  middle zero a k = refl
  middle (suc s) a k = middle s (suc (s + a)) (suc k)

  source : (s a k : ℕ) → D.Source s a k ≡ D.O.D (source-stage s a) (suc (homotopy-index s k))
  source zero a k = refl
  source (suc s) a k = source s (suc (s + a)) (suc k)

  target : (s a k : ℕ) → D.Target s a k ≡ D.O.D (suc (source-stage s a)) (homotopy-index s k)
  target zero a k = refl
  target (suc s) a k = target s (suc (s + a)) (suc k)

  j-square : (s a k : ℕ) (x : fst (D.Source s a k))
    → Coordinate.move (middle s a k) (fst (D.root-j s a k) x)
      ≡ fst (D.O.j (source-stage s a) (homotopy-index s k)) (Coordinate.move (source s a k) x)
  j-square zero a k x = cong (λ e → fst (LinearIso.forward e) (fst (D.O.j a k) x))
      (path-iso-refl (D.O.E a k))
    ∙ sym (cong (fst (D.O.j a k))
        (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (D.O.D a (suc k)))))
  j-square (suc s) a k x = j-square s (suc (s + a)) (suc k) x

  k-square : (s a k : ℕ) (x : fst (D.Middle s a k))
    → Coordinate.move (target s a k) (fst (D.root-k s a k) x)
      ≡ fst (D.O.k (source-stage s a) (homotopy-index s k)) (Coordinate.move (middle s a k) x)
  k-square zero a k x = cong (λ e → fst (LinearIso.forward e) (fst (D.O.k a k) x))
      (path-iso-refl (D.O.D (suc a) k))
    ∙ sym (cong (fst (D.O.k a k))
        (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (D.O.E a k))))
  k-square (suc s) a k x = k-square s (suc (s + a)) (suc k) x
