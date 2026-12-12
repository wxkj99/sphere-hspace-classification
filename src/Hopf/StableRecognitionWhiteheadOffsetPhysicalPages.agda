{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetPhysicalPages where

-- Finite offset equivalences at the same physical (p,q), including the
-- original finite-comparison collar and its actual monus selectors.
-- Their use is guarded by exact additive coordinates, not by treating
-- truncated subtraction as an invertible operation.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionMappingCoefficients using (height)
open import Hopf.StableRecognitionIntegralModules using (ℤRing)
open import Hopf.StableRecognitionIndexedShiftFinite using (compose-equiv)
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedFinitePages as FinitePages
import Hopf.StableRecognitionDerivedCoordinates as Original
import Hopf.StableRecognitionOffsetCoordinates as Coordinates
import Hopf.StableRecognitionWhiteheadFiniteOffsetPages as Offset

module Sections (B : Type) (F : B → Type) where
  page : (M s p q : ℕ) → LeftModule ℤRing ℓ-zero
  page M s p q = Pages.Sections.E B F M s
    (Coordinates.stage-index M s p q) (Coordinates.loop-index M s p q)

  coordinate : ∀ {M s p q} (c : Coordinates M s p q)
    → LinearIso (page M s p q) (Pages.Sections.E B F M s (Coordinates.a c) (Coordinates.k c))
  coordinate {M} {s} c = path-iso (cong₂ (Pages.Sections.E B F M s)
    (Coordinates.selected-a c) (Coordinates.selected-k c))

  equivalence : ∀ {M s p q} (amount : ℕ) (c : Coordinates M s p q)
    → LeftModuleEquiv (page M s p q) (page (amount + M) s p q)
  equivalence {M} {s} amount c = compose-equiv (linear-equivalence (coordinate c))
    (compose-equiv (Offset.Sections.additive-E B F amount M s (Coordinates.a c) (Coordinates.k c))
      (linear-equivalence (inverse (coordinate (Coordinates.shift amount c)))))

  height-equivalence : ∀ {M s p q} (amount : ℕ) (c : Coordinates M s p q)
    → LeftModuleEquiv (page M s p q) (page (height amount M) s p q)
  height-equivalence {M} {s} amount c = compose-equiv (linear-equivalence (coordinate c))
    (compose-equiv (Offset.Sections.E-equivalence B F amount M s (Coordinates.a c) (Coordinates.k c))
      (linear-equivalence (inverse (coordinate (Coordinates.shift-height amount c)))))

  bounded : (amount D s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
    → LeftModuleEquiv (FinitePages.At.page B F D s p q) (page (amount + offset D) s p q)
  bounded amount D s p q pages total = equivalence amount (Original.selected D s p q pages total)

  double-bounded : (D s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
    → LeftModuleEquiv (FinitePages.At.page B F D s p q) (page (offset D + offset D) s p q)
  double-bounded D s p q pages total = bounded (offset D) D s p q pages total
