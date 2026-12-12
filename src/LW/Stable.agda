{-# OPTIONS --safe --lossy-unification #-}
open import Cubical.Foundations.Prelude using (ℓ-zero)
open import LW.AdemParameters using (ZeroOne)

module LW.Stable (z₁ : ZeroOne ℓ-zero) where

open import LW.StableVanishing public using (vanish)
open import LW.StableStability z₁ public using (stable ; stable-law)
open import LW.StableAdditive z₁ public using (additive)
