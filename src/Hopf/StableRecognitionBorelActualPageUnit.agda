{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualPageUnit where

-- Unconditional left units on every actual finite page.  The initial
-- unit is the original ordinary-normalized BorelUnitSurvivors class;
-- successors are exactly its original retained cycles and H-next.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelInitialUnitNormalization as Normalize
import Hopf.StableRecognitionBorelFiniteInitialUnit as Initial
import Hopf.StableRecognitionBorelPageUnitInduction as Induction

module At (m : ℕ) (positive : 0 < m) (D : ℕ) where
  private
    module F = First.PathFibration m positive D 0 0 zero-≤
    module U = Units.At m positive D
    module I = Induction.At m positive D
    module N = Normalize.At m positive D

  initial : I.LeftUnit 0 zero-≤
  initial p q total y = Initial.At.formula F.B F.F.Fiber F.simply-connected D p q total
    (U.unit 0 zero-≤) y (N.unit zero-≤ zero-≤)

  private module Result = I.FromInitial initial

  left-unit : (s : ℕ) (pages : s ≤ guard D) → I.LeftUnit s pages
  left-unit = Result.left-unit
