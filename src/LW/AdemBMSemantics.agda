{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSemantics where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Vec using (Vec)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemInterpret using (module Interpretation)
open import LW.AdemBMCartanData using (tvH)

module Semantics {ℓ : Level} {W : Type ℓ} (cs : (n : ℕ) → Vec (H n W) 7) where
  module I = Interpretation {ℓ = ℓ} {W = W} cs

  opaque
    semantic-step : {n : ℕ} (p : Polynomial n) (q : Polynomial (suc (suc n)))
      → _+ₕ_ {n = suc (suc n)} {G = ℤ/2} {A = RP × (RP × W)}
          (tvH {Z = RP × (RP × W)} n (uH {W = RP × W}) I.vH (I.interpret p))
          (I.interpret q)
        ≡ I.interpret (tv p ⊞ q)
    semantic-step p q = refl
