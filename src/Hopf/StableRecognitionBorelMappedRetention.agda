{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappedRetention where

-- A map of actual path fibrations sends each universal retained class
-- to the displayed physical cycle, whose actual quotient is exactly the
-- next member of the same mapped family.  This supplies the per-page
-- representative invariant required when defining Phi_r on words.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelUniversalPositive as U
import Hopf.StableRecognitionBorelUniversalUnits as Units
import Hopf.StableRecognitionBorelUniversalRetention as Universal
import Hopf.StableRecognitionBorelMappedPositive as Mapped
import Hopf.StableRecognitionBorelPhysicalCycles as Cycles

module At (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) where
  private
    module P = Finite.At (typ A) (Path.At.Fiber A) D
    module M = Cycles.FamilyMap (EM ℤ/2 (suc m)) (typ A)
      (Path.At.Fiber (EM∙ ℤ/2 (suc m))) (Path.At.Fiber A)
      (fst base) (Path.Map.on-fiber base) D

  module Source (r : ℕ) (before : r < predℕ m) where
    private
      step-pages = Universal.pages m D positive bound r before
      total = U.source-total m D bound
      module C = M.Cell r 0 m step-pages total
    module Step = P.Step r 0 m step-pages total
    module H = Homology Step.Concrete.actual-window

    cycle : H.Cycles.H₁
    cycle = C.physical-cycle (Universal.source-cycle m D positive bound r before)

    value : fst cycle ≡ Mapped.source-family m D positive bound A base r (<-weaken before)
    value = C.physical-value (Universal.source-cycle m D positive bound r before)
      ∙ cong (fst (Mapped.map m D A base r 0 m)) (Universal.source-value m D positive bound r before)

    next : Mapped.source-family m D positive bound A base (suc r) before
      ≡ fst (LinearIso.forward Step.next-page-coordinates) (H.cycle-class cycle)
    next = cong (fst (Mapped.map m D A base (suc r) 0 m))
      (Universal.source-next m D positive bound r before)
      ∙ C.on-physical-cycle (Universal.source-cycle m D positive bound r before)

  module Target (r : ℕ) (before : r < predℕ m) where
    private
      step-pages = Universal.pages m D positive bound r before
      total = Units.target-total m D bound
      module C = M.Cell r (suc m) 0 step-pages total
    module Step = P.Step r (suc m) 0 step-pages total
    module H = Homology Step.Concrete.actual-window

    cycle : H.Cycles.H₁
    cycle = C.physical-cycle (Universal.target-cycle m D positive bound r before)

    value : fst cycle ≡ Mapped.target-family m D positive bound A base r (<-weaken before)
    value = C.physical-value (Universal.target-cycle m D positive bound r before)
      ∙ cong (fst (Mapped.map m D A base r (suc m) 0)) (Universal.target-value m D positive bound r before)

    next : Mapped.target-family m D positive bound A base (suc r) before
      ≡ fst (LinearIso.forward Step.next-page-coordinates) (H.cycle-class cycle)
    next = cong (fst (Mapped.map m D A base (suc r) (suc m) 0))
      (Universal.target-next m D positive bound r before)
      ∙ C.on-physical-cycle (Universal.target-cycle m D positive bound r before)
