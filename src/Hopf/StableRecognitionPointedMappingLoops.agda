{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionPointedMappingLoops where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace
  using (Ω; Ω^_; Ω→; Ω^→; Ω→pres∙; Ω^→pres∙; ΩfunExtIso; ·→Ω)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; SmashAdjIso)

module At (Y Z : Pointed₀) where

  step : Ω (Y →∙ Z ∙) →∙ (Y →∙ Ω Z ∙)
  step = Iso.fun (ΩfunExtIso Y Z) , refl

  opaque
    step-add : (p q : typ (Ω (Y →∙ Z ∙)))
      → fst step (p ∙ q) ≡ ·→Ω (fst step p) (fst step q)
    step-add p q = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ y → cong-∙ (λ f → fst f y) p q)

transpose : (Y Z : Pointed₀) (k : ℕ)
  → (Ω^ k) (Y →∙ Z ∙) →∙ (Y →∙ (Ω^ k) Z ∙)
transpose Y Z zero = id∙ (Y →∙ Z ∙)
transpose Y Z (suc k) = At.step Y ((Ω^ k) Z) ∘∙ Ω→ (transpose Y Z k)

opaque
  transpose-add : (Y Z : Pointed₀) (k : ℕ)
    (p q : typ ((Ω^ (suc k)) (Y →∙ Z ∙)))
    → fst (transpose Y Z (suc k)) (p ∙ q)
      ≡ ·→Ω (fst (transpose Y Z (suc k)) p)
             (fst (transpose Y Z (suc k)) q)
  transpose-add Y Z k p q =
    cong (fst (At.step Y ((Ω^ k) Z))) (Ω→pres∙ (transpose Y Z k) p q)
    ∙ At.step-add Y ((Ω^ k) Z)
      (fst (Ω→ (transpose Y Z k)) p) (fst (Ω→ (transpose Y Z k)) q)

module Smash (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) where

  curried : X →∙ (Y →∙ Z ∙)
  curried = Iso.fun SmashAdjIso μ

  adjoint : (k : ℕ) → (Ω^ k) X →∙ (Y →∙ (Ω^ k) Z ∙)
  adjoint k = transpose Y Z k ∘∙ Ω^→ k curried

  opaque
    adjoint-add : (k : ℕ) (p q : typ ((Ω^ (suc k)) X))
      → fst (adjoint (suc k)) (p ∙ q)
        ≡ ·→Ω (fst (adjoint (suc k)) p) (fst (adjoint (suc k)) q)
    adjoint-add k p q =
      cong (fst (transpose Y Z (suc k))) (Ω^→pres∙ curried k p q)
      ∙ transpose-add Y Z k
        (fst (Ω^→ (suc k) curried) p) (fst (Ω^→ (suc k) curried) q)
