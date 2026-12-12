{-# OPTIONS --safe --lossy-unification #-}
module LW.Adem where

open import Cubical.Foundations.Prelude
open import LW.AdemRows public
open import LW.AdemParameters public
open import LW.AdemTransport
open import LW.AdemHorner
open import LW.AdemInterpret
open import LW.AdemExpansion
open import LW.AdemMaster public
open import LW.AdemBM
open import LW.AdemFinish

-- Exactly the three inputs delegated to the stability development.
-- No polynomial-comparison or Adem identity is assumed.
module Assuming {ℓ : Level}
  (V : Vanishing ℓ) (Z₁ : ZeroOne ℓ) (Add : Additive ℓ) where

  A5 : {W : Type ℓ} → A5Statement W
  A5 x = ForClass.A5-from-BM-expansion x
    (BMProof.For.BM-expansion V Z₁ Add x)
