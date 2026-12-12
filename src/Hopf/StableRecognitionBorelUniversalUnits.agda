{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUniversalUnits where

-- The initial universal target is the specified degree-zero coefficient
-- unit applied to the identity class.  Both retained families begin at
-- exactly their named initial elements.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionBorelUniversalPositive as U
import Hopf.StableRecognitionBorelUniversalInitial as Initial
import Hopf.StableRecognitionBorelEMPositive as Fundamental
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelUnitNormalization as Units
import Hopf.StableRecognitionBorelConstantCoefficients as Constant

target-total : (m D : ℕ) → suc m ≤ D → suc m + 0 ≤ guard D
target-total m D bound = subst (_≤ guard D) (sym (+-zero (suc m))) (≤-suc (≤-suc bound))

target-initial-normalization : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  → Iso.fun (fst (First.PathFibration.ordinary m (U.canonical-positive m positive) D (suc m) 0
      (target-total m D bound))) (U.target-initial m D positive bound)
    ≡ Constant.insert (EM ℤ/2 m) (EM ℤ/2 (suc m)) (suc m) (Fundamental.fundamental (suc m))
target-initial-normalization zero D positive bound = Empty.rec (¬-<-zero positive)
target-initial-normalization (suc n) D positive bound = Initial.InWindow.target-initial-formula n D bound
  ∙ Units.At.inverse-is-insert (suc n) zero-<suc (EM ℤ/2 (suc (suc n))) (suc (suc n))
      (Fundamental.fundamental (suc (suc n)))

source-at-zero : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (v : fst (U.page m D 0 0 m))
  → fst (LinearIso.backward (U.source-to-initial m D positive bound 0 zero-≤)) v ≡ v
source-at-zero zero D positive bound v = Empty.rec (¬-<-zero positive)
source-at-zero (suc n) D positive bound v = refl

target-at-zero : (m D : ℕ) (positive : 0 < m) (bound : suc m ≤ D)
  (v : fst (U.page m D 0 (suc m) 0))
  → fst (LinearIso.backward (U.target-to-initial m D positive bound 0 zero-≤)) v ≡ v
target-at-zero zero D positive bound v = Empty.rec (¬-<-zero positive)
target-at-zero (suc n) D positive bound v = refl
