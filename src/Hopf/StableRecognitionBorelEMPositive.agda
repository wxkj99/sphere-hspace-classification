{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelEMPositive where

-- Uniform positive-degree interface, including N=1.  The chosen
-- fundamental class is literally represented by the identity map.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using () renaming (fone to one2)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.AbGroup using (AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionBorelEMFundamental as Higher
import Hopf.StableRecognitionBorelEMFundamentalOne as One

fundamental : (N : ℕ) → E.coHom N ℤ/2 (EM ℤ/2 N)
fundamental N = ST.∣ (λ x → x) ∣₂

coordinates : (N : ℕ) → 0 < N → AbGroupIso (E.coHomGr N ℤ/2 (EM ℤ/2 N)) ℤ/2
coordinates zero positive = Empty.rec (¬-<-zero positive)
coordinates (suc zero) positive = One.fundamental-group-iso
coordinates (suc (suc n)) positive = Higher.At.fundamental-group-iso n

fundamental-one : (N : ℕ) (positive : 0 < N)
  → Iso.fun (fst (coordinates N positive)) (fundamental N) ≡ one2
fundamental-one zero positive = Empty.rec (¬-<-zero positive)
fundamental-one (suc zero) positive = One.fundamental-one
fundamental-one (suc (suc n)) positive = Higher.At.fundamental-one n
