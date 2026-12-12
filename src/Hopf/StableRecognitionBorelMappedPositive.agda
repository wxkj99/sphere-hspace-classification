{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappedPositive where

-- The actual mapped fundamental transgression for any positive fibre
-- degree.  The original pointed map is used unchanged, including its
-- basepoint path, even when its target degree is a dyadic expression.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelDerivedMap as Maps
import Hopf.StableRecognitionBorelUniversalPositive as Universal
import Hopf.StableRecognitionBorelUniversalTransgression as Core
import Hopf.StableRecognitionBorelUniversalInitial as Initial

page : (A : Pointed₀) (D r p q : ℕ) → LeftModule Integral.ℤRing ℓ-zero
page A D = Finite.At.page (typ A) (Path.At.Fiber A) D

map : (m D : ℕ) (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) (r p q : ℕ)
  → LeftModuleHom (Universal.page m D r p q) (page A D r p q)
map m D A base = Maps.FamilyMap.map (EM ℤ/2 (suc m)) (typ A)
  (Path.At.Fiber (EM∙ ℤ/2 (suc m))) (Path.At.Fiber A) (fst base) (Path.Map.on-fiber base) D

source : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) → fst (page A D (predℕ m) 0 m)
source m D positive bound A base = fst (map m D A base (predℕ m) 0 m) (Universal.source m D positive bound)

target : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) → fst (page A D (predℕ m) (suc m) 0)
target m D positive bound A base = fst (map m D A base (predℕ m) (suc m) 0) (Universal.target m D positive bound)

differential : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m))
  → LeftModuleHom (page A D (predℕ m) 0 m) (page A D (predℕ m) (suc m) 0)
differential zero D positive bound A base = Empty.rec (¬-<-zero positive)
differential (suc n) D positive bound A base = Maps.FamilyMap.Arrow.target-differential
  (EM ℤ/2 (suc (suc n))) (typ A) (Path.At.Fiber (EM∙ ℤ/2 (suc (suc n)))) (Path.At.Fiber A)
  (fst base) (Path.Map.on-fiber base) D n 0 0
  (Core.InWindow.S.critical-pages n D bound) (Initial.InWindow.target-total n D bound)

differential-natural : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) (v : fst (Universal.page m D (predℕ m) 0 m))
  → fst (map m D A base (predℕ m) (suc m) 0) (fst (Universal.differential m D positive bound) v)
    ≡ fst (differential m D positive bound A base) (fst (map m D A base (predℕ m) 0 m) v)
differential-natural zero D positive bound A base v = Empty.rec (¬-<-zero positive)
differential-natural (suc n) D positive bound A base = Maps.FamilyMap.Arrow.differential-natural
  (EM ℤ/2 (suc (suc n))) (typ A) (Path.At.Fiber (EM∙ ℤ/2 (suc (suc n)))) (Path.At.Fiber A)
  (fst base) (Path.Map.on-fiber base) D n 0 0
  (Core.InWindow.S.critical-pages n D bound) (Initial.InWindow.target-total n D bound)

transgression : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m))
  → fst (differential m D positive bound A base) (source m D positive bound A base)
    ≡ target m D positive bound A base
transgression m D positive bound A base =
  sym (differential-natural m D positive bound A base (Universal.source m D positive bound))
    ∙ cong (fst (map m D A base (predℕ m) (suc m) 0)) (Universal.transgression m D positive bound)

source-family : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) (r : ℕ) → r ≤ predℕ m → fst (page A D r 0 m)
source-family m D positive bound A base r pages = fst (map m D A base r 0 m)
  (fst (LinearIso.backward (Universal.source-to-initial m D positive bound r pages))
    (Universal.source-initial m D positive bound))

target-family : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m)) (r : ℕ) → r ≤ predℕ m → fst (page A D r (suc m) 0)
target-family m D positive bound A base r pages = fst (map m D A base r (suc m) 0)
  (fst (LinearIso.backward (Universal.target-to-initial m D positive bound r pages))
    (Universal.target-initial m D positive bound))

source-family-critical : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m))
  → source-family m D positive bound A base (predℕ m) ≤-refl ≡ source m D positive bound A base
source-family-critical m D positive bound A base =
  cong (fst (map m D A base (predℕ m) 0 m)) (sym (Universal.source-representative m D positive bound))

target-family-critical : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (A : Pointed₀) (base : A →∙ EM∙ ℤ/2 (suc m))
  → target-family m D positive bound A base (predℕ m) ≤-refl ≡ target m D positive bound A base
target-family-critical m D positive bound A base =
  cong (fst (map m D A base (predℕ m) (suc m) 0)) (sym (Universal.target-representative m D positive bound))
