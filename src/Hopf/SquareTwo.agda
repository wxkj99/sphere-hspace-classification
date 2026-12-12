{-# OPTIONS --safe #-}
module Hopf.SquareTwo where

open import Cubical.Data.Nat using (zero; suc)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as E
open import Hopf.RelationRows using (RowExact; CompleteColon)
open import Hopf.SquareTwoExactness using (from-associative)
open import Hopf.SquareTwoAssociative using (associative)
import Hopf.SquareOneExactness as One

-- The ξ₂ coefficient now descends through every presentation edge.
-- The explicit contraction supplies actual right-ideal coefficients.
right-exact : ∀ k → RowExact k 1
right-exact = from-associative associative

-- This complete low-height slice is also used to compare any two
-- normalized choices of z₀₂ in the height-induction base case.
complete-one : CompleteColon 1
complete-one zero h = One.right-exact 1
complete-one (suc zero) h = right-exact 1
complete-one (suc (suc j)) h = E.rec (¬-<-zero (pred-≤-pred h))
