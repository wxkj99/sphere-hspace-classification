{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMCartan where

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
open PlusBis

open import LW.AdemBMCartanData public
open import LW.AdemBMProduct using (module ProductStep)

module CartanStep {ℓ : Level}
  (vanishing : Vanishing ℓ) (zeroOne : ZeroOne ℓ) (additivity : Additive ℓ) where

  opaque
    T-positive : {Y : Type ℓ} (k : ℕ) (v : H 1 Y) (a : H (suc k) Y)
      → T (suc (suc k)) (raise {W = Y} (suc k) v a)
        ≡ subst (λ d → H d (RP × Y)) (step-degree k)
            (tvH (2 + (k + k)) (uH {W = Y})
              (pullH {Z = Y} {W = RP × Y} 1 snd v) (T (suc k) a))
    T-positive {Y = Y} k v a = CartanH {Y = Y} 1 (suc k) v a
      ∙ reindex-path (λ d → H d (RP × Y)) (4 + (k + k)) (3 + (k + suc k))
          (Cartan-degree 1 (suc k)) (step-degree k)
          (cupH {Z = RP × Y} (1 +' 1) ((suc k) +' (suc k)) (T 1 v) (T (suc k) a))
      ∙ cong (subst (λ d → H d (RP × Y)) (step-degree k))
          (ProductStep.product-T-one {ℓ = ℓ} vanishing zeroOne additivity {Y = Y} (2 + (k + k)) v (T (suc k) a))
