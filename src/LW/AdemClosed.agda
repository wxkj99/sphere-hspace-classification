{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemClosed where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase using (H ; SqH)
open import LW.Adem using (module Assuming)
open import LW.AdemParameters using (ZeroOne)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
import LW.Stable as Stable

private
  z₁ : ZeroOne ℓ-zero
  z₁ = SqH-zero-deg1

  module S = Stable z₁

opaque
  -- Exactly the a5 interface consumed by Sphere.AssocFinal.WithA5.
  A5-LW : {Z : Type₀} (x : H 6 Z)
    → _+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
        (_+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
          (SqH {Z = Z} 10 1 (9 , refl) (SqH {Z = Z} 6 4 (2 , refl) x))
          (SqH {Z = Z} 9 2 (7 , refl) (SqH {Z = Z} 6 3 (3 , refl) x)))
        (SqH {Z = Z} 7 4 (3 , refl) (SqH {Z = Z} 6 1 (5 , refl) x))
      ≡ 0ₕ 11 {G = ℤ/2} {A = Z}
  A5-LW {Z = Z} x = Assuming.A5 {ℓ = ℓ-zero}
    S.vanish z₁ S.additive {W = Z} x
