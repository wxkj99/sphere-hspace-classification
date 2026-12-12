{-# OPTIONS --safe #-}
module Hopf.StableRecognitionIndexedInitialShift where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Algebra.Ring
open import Hopf.StableRecognitionIndexedCouple

-- For the initial couple both shifts commute with all adjacent
-- coordinates definitionally.  Commutation with later derivation is
-- not asserted by this definition.
step : ∀ {ℓ} {R : Ring ℓ} → IndexedCouple R zero → IndexedCouple R zero
step C .IndexedCouple.D a k = IndexedCouple.D C (suc a) (suc k)
step C .IndexedCouple.E a k = IndexedCouple.E C (suc a) (suc k)
step C .IndexedCouple.i a k = IndexedCouple.i C (suc a) (suc k)
step C .IndexedCouple.j a k = IndexedCouple.j C (suc a) (suc k)
step C .IndexedCouple.k a k = IndexedCouple.k C (suc a) (suc k)
step C .IndexedCouple.i-j a k = IndexedCouple.i-j C (suc a) (suc k)
step C .IndexedCouple.j-k a k = IndexedCouple.j-k C (suc a) (suc k)
step C .IndexedCouple.k-i a k = IndexedCouple.k-i C (suc a) (suc k)
