{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelDueDifferential where

-- The named mapped transgression is the actual DOWN map of the source
-- physical window. Its target is inserted through the specified
-- outgoing-neighbour coordinate, including the first-quadrant decision.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionDerivedGridCoherence as Coherent
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelMappedPositive as Mapped
import Hopf.StableRecognitionBorelUniversalPositive as Universal
import Hopf.StableRecognitionBorelUniversalUnits as Units
import Hopf.StableRecognitionBorelUniversalTransgression as Core

pages : (m D : ℕ) → 0 < m → suc m ≤ D → suc (predℕ m) ≤ guard D
pages zero D positive bound = Empty.rec (¬-<-zero positive)
pages (suc n) D positive bound = Core.InWindow.S.critical-pages n D bound

module Source (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (A : Pointed₀) where
  private
    module P = Finite.At (typ A) (Path.At.Fiber A) D
  module Step = P.Step (predℕ m) 0 m (pages m D positive bound) (Universal.source-total m D bound)

lower-target : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (A : Pointed₀)
  → LinearIso (Mapped.page A D (predℕ m) (suc m) 0)
      (Window.lower (Source.Step.Concrete.actual-window m D positive bound A))
lower-target zero D positive bound A = Empty.rec (¬-<-zero positive)
lower-target (suc n) D positive bound A = compose
  (P.coordinate (Coordinates.outgoing S.next-position 0 refl)) (inverse S.lower-coordinate)
  where
  module P = Finite.At (typ A) (Path.At.Fiber A) D
  module S = Source.Step (suc n) D positive bound A

outgoing-formula : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (A : Pointed₀)
  (base : A →∙ EM∙ ℤ/2 (suc m)) (v : fst (Mapped.page A D (predℕ m) 0 m))
  → fst (Window.down (Source.Step.Concrete.actual-window m D positive bound A)) v
    ≡ fst (LinearIso.forward (lower-target m D positive bound A))
      (fst (Mapped.differential m D positive bound A base) v)
outgoing-formula zero D positive bound A base v = Empty.rec (¬-<-zero positive)
outgoing-formula (suc n) D positive bound A base v =
  cong (fst (LinearIso.backward S.lower-coordinate))
    (sym (LinearIso.section target-coordinate
      (fst (Window.down S.native) (fst (LinearIso.forward S.center-coordinate) v))))
    ∙ cong (fst (LinearIso.forward (lower-target (suc n) D positive bound A)))
      (sym (C.incoming-is-source-outgoing v))
  where
  module P = Finite.At (typ A) (Path.At.Fiber A) D
  module S = Source.Step (suc n) D positive bound A
  target-coordinate = P.coordinate (Coordinates.outgoing S.next-position 0 refl)
  module C = Coherent.At (typ A) (Path.At.Fiber A) D n 0 0
    (pages (suc n) D positive bound) (Units.target-total (suc n) D bound)
    (Universal.source-total (suc n) D bound)

transgression : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D) (A : Pointed₀)
  (base : A →∙ EM∙ ℤ/2 (suc m))
  → fst (Window.down (Source.Step.Concrete.actual-window m D positive bound A))
      (Mapped.source m D positive bound A base)
    ≡ fst (LinearIso.forward (lower-target m D positive bound A))
      (Mapped.target m D positive bound A base)
transgression m D positive bound A base = outgoing-formula m D positive bound A base
  (Mapped.source m D positive bound A base)
    ∙ cong (fst (LinearIso.forward (lower-target m D positive bound A)))
      (Mapped.transgression m D positive bound A base)
