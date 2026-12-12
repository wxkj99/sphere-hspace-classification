{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ)
open import LW.CohBase
open import LW.CohKunneth using (Coeffsˣ)
open import LW.CohCartan using (T-Cartan ; Cartan-degree)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemParameters
open import LW.AdemExpansion
open import LW.AdemFinish
open PlusBis

open import LW.AdemBMCartan public

module Core {ℓ : Level}
  (vanishing : Vanishing ℓ) (zeroOne : ZeroOne ℓ) (additivity : Additive ℓ) where


  opaque
    T-raise6 : {Y : Type ℓ} (v : H 1 Y) (a : H 6 Y)
      → T 7 (raise {W = Y} 6 v a)
        ≡ (raise {W = RP × Y} 13 (uH {W = Y}) (raise {W = RP × Y} 12 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 6 a))
          +[ 14 ]ₕ raise {W = RP × Y} 13 (pullH {Z = Y} {W = RP × Y} 1 snd v) (raise {W = RP × Y} 12 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 6 a)))
    T-raise6 {Y = Y} v a = CartanStep.T-positive {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} 5 v a
      ∙ transportRefl (tvH 12 (uH {W = Y})
          (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 6 a))

  opaque
    T-raise7 : {Y : Type ℓ} (v : H 1 Y) (a : H 7 Y)
      → T 8 (raise {W = Y} 7 v a)
        ≡ (raise {W = RP × Y} 15 (uH {W = Y}) (raise {W = RP × Y} 14 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 7 a))
          +[ 16 ]ₕ raise {W = RP × Y} 15 (pullH {Z = Y} {W = RP × Y} 1 snd v) (raise {W = RP × Y} 14 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 7 a)))
    T-raise7 {Y = Y} v a = CartanStep.T-positive {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} 6 v a
      ∙ transportRefl (tvH 14 (uH {W = Y})
          (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 7 a))

  opaque
    T-raise8 : {Y : Type ℓ} (v : H 1 Y) (a : H 8 Y)
      → T 9 (raise {W = Y} 8 v a)
        ≡ (raise {W = RP × Y} 17 (uH {W = Y}) (raise {W = RP × Y} 16 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 8 a))
          +[ 18 ]ₕ raise {W = RP × Y} 17 (pullH {Z = Y} {W = RP × Y} 1 snd v) (raise {W = RP × Y} 16 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 8 a)))
    T-raise8 {Y = Y} v a = CartanStep.T-positive {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} 7 v a
      ∙ transportRefl (tvH 16 (uH {W = Y})
          (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 8 a))

  opaque
    T-raise9 : {Y : Type ℓ} (v : H 1 Y) (a : H 9 Y)
      → T 10 (raise {W = Y} 9 v a)
        ≡ (raise {W = RP × Y} 19 (uH {W = Y}) (raise {W = RP × Y} 18 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 9 a))
          +[ 20 ]ₕ raise {W = RP × Y} 19 (pullH {Z = Y} {W = RP × Y} 1 snd v) (raise {W = RP × Y} 18 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 9 a)))
    T-raise9 {Y = Y} v a = CartanStep.T-positive {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} 8 v a
      ∙ transportRefl (tvH 18 (uH {W = Y})
          (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 9 a))

  opaque
    T-raise10 : {Y : Type ℓ} (v : H 1 Y) (a : H 10 Y)
      → T 11 (raise {W = Y} 10 v a)
        ≡ (raise {W = RP × Y} 21 (uH {W = Y}) (raise {W = RP × Y} 20 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 10 a))
          +[ 22 ]ₕ raise {W = RP × Y} 21 (pullH {Z = Y} {W = RP × Y} 1 snd v) (raise {W = RP × Y} 20 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 10 a)))
    T-raise10 {Y = Y} v a = CartanStep.T-positive {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} 9 v a
      ∙ transportRefl (tvH 20 (uH {W = Y})
          (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 10 a))

  opaque
    T-raise11 : {Y : Type ℓ} (v : H 1 Y) (a : H 11 Y)
      → T 12 (raise {W = Y} 11 v a)
        ≡ (raise {W = RP × Y} 23 (uH {W = Y}) (raise {W = RP × Y} 22 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 11 a))
          +[ 24 ]ₕ raise {W = RP × Y} 23 (pullH {Z = Y} {W = RP × Y} 1 snd v) (raise {W = RP × Y} 22 (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 11 a)))
    T-raise11 {Y = Y} v a = CartanStep.T-positive {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} 10 v a
      ∙ transportRefl (tvH 22 (uH {W = Y})
          (pullH {Z = Y} {W = RP × Y} 1 snd v) (T 11 a))

