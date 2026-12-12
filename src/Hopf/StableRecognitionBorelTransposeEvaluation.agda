{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionBorelTransposeEvaluation where

-- Evaluation at an arbitrary fixed right input commutes with every
-- finite transpose. All maps are pointed, retaining the corrections
-- needed before taking additional loops in the other input.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙; Ω^→∘∙)
import Hopf.StableRecognitionPointedMappingLoops as Mapping

evaluate : (Y Z : Pointed₀) → typ Y → (Y →∙ Z ∙) →∙ Z
evaluate Y Z y = (λ f → fst f y) , refl

opaque
  step : (Y Z : Pointed₀) (y : typ Y)
    → evaluate Y (Ω Z) y ∘∙ Mapping.At.step Y Z ≡ Ω→ (evaluate Y Z y)
  step Y Z y = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ p i j → doubleCompPath-filler refl (λ k → fst (p k) y) refl i j)

  transpose : (Y Z : Pointed₀) (y : typ Y) (k : ℕ)
    → evaluate Y ((Ω^ k) Z) y ∘∙ Mapping.transpose Y Z k
      ≡ Ω^→ k (evaluate Y Z y)
  transpose Y Z y zero = ∘∙-idˡ (evaluate Y Z y)
  transpose Y Z y (suc k) =
    sym (∘∙-assoc (evaluate Y ((Ω^ (suc k)) Z) y)
      (Mapping.At.step Y ((Ω^ k) Z)) (Ω→ (Mapping.transpose Y Z k)))
    ∙ cong (_∘∙ Ω→ (Mapping.transpose Y Z k)) (step Y ((Ω^ k) Z) y)
    ∙ sym (Ω→∘∙ (evaluate Y ((Ω^ k) Z) y) (Mapping.transpose Y Z k))
    ∙ cong Ω→ (transpose Y Z y k)

module Smash (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) where
  private
    module M = Mapping.Smash X Y Z μ

  fixed-right : typ Y → X →∙ Z
  fixed-right y = evaluate Y Z y ∘∙ M.curried

  opaque
    adjoint : (k : ℕ) (y : typ Y)
      → evaluate Y ((Ω^ k) Z) y ∘∙ M.adjoint k ≡ Ω^→ k (fixed-right y)
    adjoint k y =
      sym (∘∙-assoc (evaluate Y ((Ω^ k) Z) y)
        (Mapping.transpose Y Z k) (Ω^→ k M.curried))
      ∙ cong (_∘∙ Ω^→ k M.curried) (transpose Y Z y k)
      ∙ sym (Ω^→∘∙ k (evaluate Y Z y) M.curried)

    value : (k : ℕ) (y : typ Y) (p : typ ((Ω^ k) X))
      → fst (fst (M.adjoint k) p) y ≡ fst (Ω^→ k (fixed-right y)) p
    value k y p = funExt⁻ (cong fst (adjoint k y)) p
