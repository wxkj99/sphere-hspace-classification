{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUniversalRetention where

-- Explicit actual physical-grid cycles for every precritical universal
-- survival step.  Each next survivor is its actual homology quotient.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelUniversalPositive as U
import Hopf.StableRecognitionBorelUniversalUnits as Units
import Hopf.StableRecognitionBorelUniversalSurvivors as Retained

pages : (m D : ℕ) → 0 < m → suc m ≤ D → (r : ℕ) → r < predℕ m → suc r ≤ guard D
pages zero D positive bound r before = Empty.rec (¬-<-zero positive)
pages (suc n) D positive bound = Retained.InWindow.before-pages n D bound

module Source (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (r : ℕ) (before : r < predℕ m) where
  private
    module P = Finite.At (EM ℤ/2 (suc m)) (Path.At.Fiber (EM∙ ℤ/2 (suc m))) D
  module Step = P.Step r 0 m (pages m D positive bound r before) (U.source-total m D bound)
  module H = Homology Step.Concrete.actual-window

module Target (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (r : ℕ) (before : r < predℕ m) where
  private
    module P = Finite.At (EM ℤ/2 (suc m)) (Path.At.Fiber (EM∙ ℤ/2 (suc m))) D
  module Step = P.Step r (suc m) 0 (pages m D positive bound r before) (Units.target-total m D bound)
  module H = Homology Step.Concrete.actual-window

source-cycle : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (r : ℕ) (before : r < predℕ m)
  → Source.H.Cycles.H₁ m D positive bound r before
source-cycle zero D positive bound r before = Empty.rec (¬-<-zero positive)
source-cycle (suc n) D positive bound r before =
  fst (Retained.InWindow.Before.Source.W.to-cycle n D bound r before)
    (fst (LinearIso.backward (U.source-to-initial (suc n) D positive bound r (<-weaken before)))
      (U.source-initial (suc n) D positive bound))

target-cycle : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (r : ℕ) (before : r < predℕ m)
  → Target.H.Cycles.H₁ m D positive bound r before
target-cycle zero D positive bound r before = Empty.rec (¬-<-zero positive)
target-cycle (suc n) D positive bound r before =
  fst (Retained.InWindow.Before.Target.W.to-cycle n D bound r before)
    (fst (LinearIso.backward (U.target-to-initial (suc n) D positive bound r (<-weaken before)))
      (U.target-initial (suc n) D positive bound))

source-value : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (r : ℕ) (before : r < predℕ m)
  → fst (source-cycle m D positive bound r before)
    ≡ fst (LinearIso.backward (U.source-to-initial m D positive bound r (<-weaken before)))
      (U.source-initial m D positive bound)
source-value zero D positive bound r before = Empty.rec (¬-<-zero positive)
source-value (suc n) D positive bound r before = refl

target-value : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (r : ℕ) (before : r < predℕ m)
  → fst (target-cycle m D positive bound r before)
    ≡ fst (LinearIso.backward (U.target-to-initial m D positive bound r (<-weaken before)))
      (U.target-initial m D positive bound)
target-value zero D positive bound r before = Empty.rec (¬-<-zero positive)
target-value (suc n) D positive bound r before = refl

source-next : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (r : ℕ) (before : r < predℕ m)
  → fst (LinearIso.backward (U.source-to-initial m D positive bound (suc r) before))
      (U.source-initial m D positive bound)
    ≡ fst (LinearIso.forward (Source.Step.next-page-coordinates m D positive bound r before))
      (Source.H.cycle-class m D positive bound r before (source-cycle m D positive bound r before))
source-next zero D positive bound r before = Empty.rec (¬-<-zero positive)
source-next (suc n) D positive bound r before =
  Retained.InWindow.Before.Source.actual-cycle-class n D bound r before
    (fst (LinearIso.backward (U.source-to-initial (suc n) D positive bound r (<-weaken before)))
      (U.source-initial (suc n) D positive bound))

target-next : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (r : ℕ) (before : r < predℕ m)
  → fst (LinearIso.backward (U.target-to-initial m D positive bound (suc r) before))
      (U.target-initial m D positive bound)
    ≡ fst (LinearIso.forward (Target.Step.next-page-coordinates m D positive bound r before))
      (Target.H.cycle-class m D positive bound r before (target-cycle m D positive bound r before))
target-next zero D positive bound r before = Empty.rec (¬-<-zero positive)
target-next (suc n) D positive bound r before =
  Retained.InWindow.Before.Target.actual-cycle-class n D bound r before
    (fst (LinearIso.backward (U.target-to-initial (suc n) D positive bound r (<-weaken before)))
      (U.target-initial (suc n) D positive bound))
