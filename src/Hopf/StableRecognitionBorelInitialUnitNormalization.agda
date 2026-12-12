{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialUnitNormalization where

-- The actual retained unit has the constant fibre cup-unit coefficient
-- BEFORE the path-fibration coefficient change.  The original change
-- is injective and its actual degree-zero pullback preserves constants.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelConstantCoefficients as Constant
open import Hopf.StableRecognitionDerivedIndices using (guard)

module At (m : ℕ) (positive : 0 < m) (D : ℕ) where
  private
    module F = First.PathFibration m positive D 0 0 zero-≤
    module U = Units.At m positive D

  ordinary-unit : Cohomology.coHom 0
    (Cohomology.coHomGr 0 ℤ/2 (F.F.Fiber (pt F.B))) (typ F.B)
  ordinary-unit = Constant.constant (typ F.B) (Constant.constant (F.F.Fiber (pt F.B)) one2)

  change-unit : Iso.fun (fst F.Change.changeGroupIso) ordinary-unit
    ≡ Constant.constant (typ F.B) (Constant.constant (EM ℤ/2 m) one2)
  change-unit = refl

  initial : Iso.fun (fst F.Initial.ordinary) U.initial ≡ ordinary-unit
  initial = isoFunInjective (fst F.Change.changeGroupIso) _ _
    (sym (F.actual-coefficient-map U.initial) ∙ U.initial-normalization ∙ sym change-unit)

  at-bound : (total : 0 ≤ guard D)
    → Iso.fun (fst (First.PathFibration.Initial.ordinary m positive D 0 0 total)) U.initial
      ≡ ordinary-unit
  at-bound total = cong
      (λ bound → Iso.fun (fst (First.PathFibration.Initial.ordinary m positive D 0 0 bound)) U.initial)
      (isProp≤ total zero-≤) ∙ initial

  unit : (pages : 0 ≤ guard D) (total : 0 ≤ guard D)
    → Iso.fun (fst (First.PathFibration.Initial.ordinary m positive D 0 0 total)) (U.unit 0 pages)
      ≡ ordinary-unit
  unit pages = at-bound
