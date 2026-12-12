{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohCartan using (Cartan-degree)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemParameters
open import LW.AdemBMNatural public
open import LW.AdemBMOne using (module One)
open PlusBis

open import LW.AdemBMCartanData public

module ProductStep {ℓ : Level}
  (vanishing : Vanishing ℓ) (zeroOne : ZeroOne ℓ) (additivity : Additive ℓ) where

  opaque
    product-T-one : {Y : Type ℓ} (d : ℕ) (v : H 1 Y) (h : H d (RP × Y))
      → raise₂ {W = RP × Y} d (T 1 v) h
        ≡ tvH d (uH {W = Y}) (pullH {Z = Y} {W = RP × Y} 1 snd v) h
    product-T-one {Y = Y} d v h = multiply-square {Z = RP × Y} d
      (uH {W = Y}) (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 1 v) h
      (One.T-one {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} v)
