{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSourceStep where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_)
open import LW.CohBase
open import LW.CohKunneth using (Coeffsˣ)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemBMSourceAt
open import LW.AdemBMInduction

record Previous {ℓ : Level} {W : Type ℓ} (n : ℕ) : Type ℓ where
  constructor previous
  field
    vector : Coeffsˣ n W
    value : H n (RP × W)
    path : At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) n vector ≡ value

-- Step k extends the source in degree 6 + k by its next coefficient.
module Step {ℓ : Level} {W : Type ℓ} (k : ℕ)
  (prev : Previous {W = W} (6 + k)) (c : H (suc (6 + k)) W) where
  private
    n = 6 + k
    module P = Previous prev

  sourceVec : Coeffsˣ (suc n) W
  sourceVec = P.vector , c

  opaque
    vectorUnfold : sourceVec ≡ (P.vector , c)
    vectorUnfold = refl

    sourceView : Σ[ y ∈ H (suc n) (RP × W) ] At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) (suc n) sourceVec ≡ y
    sourceView = At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) (suc n) sourceVec , refl

  source : H (suc n) (RP × W)
  source = fst sourceView

  opaque
    sourcePath : At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) (suc n) sourceVec ≡ source
    sourcePath = snd sourceView

  opaque
    sourceUnfold : source ≡ _+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W}
      (raise {W = RP × W} n (uH {W = W}) P.value)
      (pullH {Z = W} {W = RP × W} (suc n) snd c)
    sourceUnfold = view-step (H n (RP × W)) (H (suc n) (RP × W))
      (raise {W = RP × W} n (uH {W = W})) (_+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W})
      (At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) n P.vector) P.value
      (pullH {Z = W} {W = RP × W} (suc n) snd c)
      (At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) (suc n) sourceVec) source P.path
      (map-path (At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) (suc n)) vectorUnfold
        ∙ᵒ eval-step {W = W} n P.vector c)
      sourcePath
