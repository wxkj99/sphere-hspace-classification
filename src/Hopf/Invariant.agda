{-# OPTIONS --safe #-}
module Hopf.Invariant where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Int using (ℤ; abs)
open import Cubical.HITs.Sn.Base using (S₊∙)
open import Cubical.Homotopy.HopfInvariant.Base using (HopfInvariant)

-- Write n = 2 + k, so 2n − 1 and the cup-square invariant have
-- exactly the indices used by Cubical, without subtraction or transports.
AttachingMap : ℕ → Type
AttachingMap k = S₊∙ (3 + k + k) →∙ S₊∙ (2 + k)

abstract
  H : (k : ℕ) → AttachingMap k → ℤ
  H = HopfInvariant

  H-library : ∀ k f → H k f ≡ HopfInvariant k f
  H-library k f = refl

UnitInvariant : (k : ℕ) → AttachingMap k → Type
UnitInvariant k f = abs (H k f) ≡ 1
