{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondGradientProductRing where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.CommRing
open import Cubical.Tactics.CommRingSolver

module At {ℓ} (R : CommRing ℓ) where
  open CommRingStr (snd R)
  opaque
    interchange : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
    interchange a b c d = solve! R
