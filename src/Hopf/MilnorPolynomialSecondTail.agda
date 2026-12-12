{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondTail where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_; pred-≤-pred; ¬-<-zero)
open import Cubical.Data.Vec.Base using (_∷_)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
open import Hopf.MilnorFiniteProfiles using (unitVec)
open import Hopf.MilnorPolynomialProfileScaling using (twiceFirst)
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialCore as Polynomial

twice-unit-outside : ∀ {N} m (i : Fin N) → m ≤ toℕ i → twiceFirst m (unitVec i) ≡ unitVec i
twice-unit-outside zero i outside = refl
twice-unit-outside (suc m) fz outside = Empty.rec (¬-<-zero outside)
twice-unit-outside (suc m) (fs i) outside = cong (0 ∷_)
  (twice-unit-outside m i (pred-≤-pred outside))

module At (N : ℕ) where
  open Polynomial.At N
  module S = Scaling.At N

  opaque
    on-variable : ∀ m (i : Fin N) → m ≤ toℕ i → S.step m (monomial (unitVec i)) ≡ monomial (unitVec i)
    on-variable m i outside = cong monomial (twice-unit-outside m i outside)
