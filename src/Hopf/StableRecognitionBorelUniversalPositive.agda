{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUniversalPositive where

-- A positive fibre degree, with no caller-supplied predecessor or
-- transport.  Case analysis on that degree instantiates the already
-- proved actual universal result.  This avoids renormalizing theta's
-- target when the dyadic degree is an opaque arithmetic expression.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelEMLowDegree as Low
import Hopf.StableRecognitionBorelEMPositive as Fundamental
import Hopf.StableRecognitionBorelUniversalInitial as Initial
import Hopf.StableRecognitionBorelUniversalSurvivors as Survivors
import Hopf.StableRecognitionBorelUniversalTransgression as Universal

canonical-positive : (m : ℕ) → 0 < m → 0 < m
canonical-positive zero positive = Empty.rec (¬-<-zero positive)
canonical-positive (suc m) positive = zero-<suc

base : (m : ℕ) → Pointed₀
base m = EM∙ ℤ/2 (suc m)

page : (m D r p q : ℕ) → LeftModule Integral.ℤRing ℓ-zero
page m D = Finite.At.page (EM ℤ/2 (suc m)) (Path.At.Fiber (base m)) D

source-total : (m D : ℕ) → suc m ≤ D → 0 + m ≤ guard D
source-total m D bound = ≤-suc (≤-suc (≤-trans ≤-sucℕ bound))

source-initial : (m D : ℕ) → 0 < m → suc m ≤ D → fst (page m D 0 0 m)
source-initial zero D positive bound = Empty.rec (¬-<-zero positive)
source-initial (suc n) D positive bound = Initial.InWindow.source-initial-class n D bound

target-initial : (m D : ℕ) → 0 < m → suc m ≤ D → fst (page m D 0 (suc m) 0)
target-initial zero D positive bound = Empty.rec (¬-<-zero positive)
target-initial (suc n) D positive bound = Initial.InWindow.target-initial-class n D bound

source-initial-normalization : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  → Iso.fun (fst (First.PathFibration.ordinary m (canonical-positive m positive) D 0 m
      (source-total m D bound))) (source-initial m D positive bound)
    ≡ Iso.fun (Low.Zero.unit-iso (suc m) zero-<suc
      (E.coHomGr m ℤ/2 (EM ℤ/2 m)))
      (Fundamental.fundamental m)
source-initial-normalization zero D positive bound = Empty.rec (¬-<-zero positive)
source-initial-normalization (suc n) D positive bound = Initial.InWindow.source-initial-formula n D bound

source-to-initial : (m D : ℕ) → 0 < m → suc m ≤ D → (r : ℕ) → r ≤ predℕ m
  → LinearIso (page m D r 0 m) (page m D 0 0 m)
source-to-initial zero D positive bound r pages = Empty.rec (¬-<-zero positive)
source-to-initial (suc n) D positive bound r pages = Survivors.InWindow.source-to-initial n D bound r pages

target-to-initial : (m D : ℕ) → 0 < m → suc m ≤ D → (r : ℕ) → r ≤ predℕ m
  → LinearIso (page m D r (suc m) 0) (page m D 0 (suc m) 0)
target-to-initial zero D positive bound r pages = Empty.rec (¬-<-zero positive)
target-to-initial (suc n) D positive bound r pages = Survivors.InWindow.target-to-initial n D bound r pages

source : (m D : ℕ) → 0 < m → suc m ≤ D → fst (page m D (predℕ m) 0 m)
source zero D positive bound = Empty.rec (¬-<-zero positive)
source (suc n) D positive bound = Survivors.InWindow.source-fundamental n D bound

target : (m D : ℕ) → 0 < m → suc m ≤ D → fst (page m D (predℕ m) (suc m) 0)
target zero D positive bound = Empty.rec (¬-<-zero positive)
target (suc n) D positive bound = Survivors.InWindow.target-fundamental n D bound

differential : (m D : ℕ) → 0 < m → suc m ≤ D
  → LeftModuleHom (page m D (predℕ m) 0 m) (page m D (predℕ m) (suc m) 0)
differential zero D positive bound = Empty.rec (¬-<-zero positive)
differential (suc n) D positive bound = Universal.InWindow.differential n D bound

transgression : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  → fst (differential m D positive bound) (source m D positive bound) ≡ target m D positive bound
transgression zero D positive bound = Empty.rec (¬-<-zero positive)
transgression (suc n) D positive bound = Universal.InWindow.fundamental-transgression n D bound

source-representative : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  → source m D positive bound ≡
    fst (LinearIso.backward (source-to-initial m D positive bound (predℕ m) ≤-refl))
      (source-initial m D positive bound)
source-representative zero D positive bound = Empty.rec (¬-<-zero positive)
source-representative (suc n) D positive bound = Survivors.InWindow.source-representative n D bound

target-representative : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  → target m D positive bound ≡
    fst (LinearIso.backward (target-to-initial m D positive bound (predℕ m) ≤-refl))
      (target-initial m D positive bound)
target-representative zero D positive bound = Empty.rec (¬-<-zero positive)
target-representative (suc n) D positive bound = Survivors.InWindow.target-representative n D bound
