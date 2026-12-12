{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMOne where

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

module One {ℓ : Level}
  (vanishing : Vanishing ℓ) (zeroOne : ZeroOne ℓ) (additivity : Additive ℓ) where
  module E = Expansion vanishing zeroOne additivity

  opaque
    T-one : {Y : Type ℓ} (y : H 1 Y)
      → T 1 y ≡ (cupH 1 1 (uH {W = Y}) (pullH {Z = Y} {W = RP × Y} 1 snd y)
        +[ 2 ]ₕ cupH 1 1 (pullH {Z = Y} {W = RP × Y} 1 snd y)
                           (pullH {Z = Y} {W = RP × Y} 1 snd y))
    T-one {Y = Y} y = E.expansion1 y
      ∙ cong₂ (_+ₕ_ {n = 2} {G = ℤ/2} {A = RP × Y}) left right
      where
      u : H 1 (RP × Y)
      u = uH {W = Y}
      y' : H 1 (RP × Y)
      y' = pullH {Z = Y} {W = RP × Y} 1 snd y
      s₀ : H 1 Y
      s₀ = SqH 1 0 (1 , refl) y
      s₁ : H 2 Y
      s₁ = SqH 1 1 (0 , refl) y
      left : raise 1 u (eval {W = Y} 1 (constantCoeffs {W = Y} 1 s₀)) ≡ cupH 1 1 u y'
      left = cong (raise 1 u)
        (eval-constant {W = Y} 1 s₀
          ∙ cong (pullH {Z = Y} {W = RP × Y} 1 snd) (zeroOne y))
      right : pullH {Z = Y} {W = RP × Y} 2 snd s₁ ≡ cupH 1 1 y' y'
      right = cong (pullH {Z = Y} {W = RP × Y} 2 snd) (SqH-top 1 y)
        ∙ pull-cup 1 1 (λ (z : RP × Y) → snd z) y y
