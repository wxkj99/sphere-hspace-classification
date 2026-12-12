{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.SqZeroZeroth where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import LW.CohBase using (H ; SqH)

-- Keep the checked geometric and coefficient-identification lemmas
-- available from the original entrypoint.
open import LW.SqZeroZerothGeometry public
open import LW.SqZeroZerothCoefficient using (SqH-zero-deg1-from-S-loop)
open import LW.SqZeroZerothTorus using (S-loop-nontrivial)

private
  variable ℓ : Level

opaque
  -- Exactly the ZeroOne input of LW.AdemParameters, at every universe.
  SqH-zero-deg1 : {W : Type ℓ} (y : H 1 W)
    → SqH 1 0 (1 , refl) y ≡ y
  SqH-zero-deg1 = SqH-zero-deg1-from-S-loop S-loop-nontrivial
