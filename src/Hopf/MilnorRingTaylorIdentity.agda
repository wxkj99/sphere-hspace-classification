{-# OPTIONS --safe #-}
module Hopf.MilnorRingTaylorIdentity where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.CommRing
open import Cubical.Tactics.CommRingSolver

module At {ℓ} (R : CommRing ℓ) where
  open CommRingStr (snd R)

  opaque
    multiply : ∀ a b c d t → (a + t · b) · (c + t · d)
      ≡ a · c + t · ((a · d + b · c) + t · (b · d))
    multiply a b c d t = solve! R

    add : ∀ a b c d t → (a + t · b) + (c + t · d)
      ≡ (a + c) + t · (b + d)
    add a b c d t = solve! R

    scalar : ∀ a b t → (t · a) · b ≡ t · (a · b)
    scalar a b t = solve! R

    shifted-product : ∀ a b s t → (s · a) · (t · b) ≡ (s · t) · (a · b)
    shifted-product a b s t = solve! R
