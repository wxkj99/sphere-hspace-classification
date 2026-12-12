{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMCommon where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ)
open import LW.CohBase using (H ; pullH)
open import LW.CohKunneth using (Coeffsˣ)
open import LW.AdemAlgebra using (raise)
open import LW.AdemHorner using (constantCoeffs ; module At)
open import LW.AdemBMNatural using (unitH)

module Paths {ℓ : Level} {W Z : Type ℓ} (f : Z → W) (u : H 1 Z) where
  module Constant (n : ℕ) (a : H n W) where
    vector : Coeffsˣ n W
    vector = constantCoeffs n a

    opaque
      path : At.evalAt f u n vector ≡ pullH n f (a +[ n ]ₕ 0ₕ n)
      path = At.evalAt-constant f u n a
        ∙ cong (pullH n f) (sym (unitH n a))

  module Step (n : ℕ) (c : Coeffsˣ n W) (a : H (suc n) W)
    (b : H n Z) (p : At.evalAt f u n c ≡ b) where
    vector : Coeffsˣ (suc n) W
    vector = c , a

    opaque
      path : At.evalAt f u (suc n) vector
        ≡ (raise n u b +[ suc n ]ₕ pullH (suc n) f (a +[ suc n ]ₕ 0ₕ (suc n)))
      path = cong₂ _+ₕ_
        (cong (raise n u) p)
        (cong (pullH (suc n) f) (sym (unitH (suc n) a)))
