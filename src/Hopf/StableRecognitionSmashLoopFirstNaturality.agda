{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopFirstNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionBorelTransposeEvaluation as Evaluate
import Hopf.StableRecognitionSmashLoopFirst as First

module Post (X Y Z W : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (h : Z →∙ W) (homogeneous : isHomogeneous W) where
  private
    module P = Evaluate.Smash X Y Z μ
    module Q = Evaluate.Smash X Y W (h ∘∙ μ)

  fixed : (y : typ Y) → h ∘∙ P.fixed-right y ≡ Q.fixed-right y
  fixed y = →∙Homogeneous≡ homogeneous refl

  natural : Ω→ h ∘∙ First.At.loop-first X Y Z μ
    ≡ First.At.loop-first X Y W (h ∘∙ μ)
  natural = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p y →
    cong (fst (Ω→ h)) (P.value 1 y p)
    ∙ sym (cong (λ f → fst f p) (Ω→∘∙ h (P.fixed-right y)))
    ∙ cong (λ f → fst (Ω→ f) p) (fixed y)
    ∙ sym (Q.value 1 y p)

module Right (X Y Y' Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (h : Y' →∙ Y) (homogeneous : isHomogeneous Z) where
  private
    module P = Evaluate.Smash X Y Z μ
    module Q = Evaluate.Smash X Y' Z (μ ∘∙ (idfun∙ X ⋀→∙ h))

  fixed : (y : typ Y') → P.fixed-right (fst h y) ≡ Q.fixed-right y
  fixed y = →∙Homogeneous≡ homogeneous refl

  natural : First.At.loop-first X Y Z μ ∘∙ (idfun∙ (Ω X) ⋀→∙ h)
    ≡ First.At.loop-first X Y' Z (μ ∘∙ (idfun∙ X ⋀→∙ h))
  natural = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p y →
    P.value 1 (fst h y) p
    ∙ cong (λ f → fst (Ω→ f) p) (fixed y)
    ∙ sym (Q.value 1 y p)

module Left (X X' Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (h : X' →∙ X) (homogeneous : isHomogeneous Z) where
  private
    module P = Evaluate.Smash X Y Z μ
    module Q = Evaluate.Smash X' Y Z (μ ∘∙ (h ⋀→∙ idfun∙ Y))

  fixed : (y : typ Y) → P.fixed-right y ∘∙ h ≡ Q.fixed-right y
  fixed y = →∙Homogeneous≡ homogeneous refl

  natural : First.At.loop-first X Y Z μ ∘∙ (Ω→ h ⋀→∙ idfun∙ Y)
    ≡ First.At.loop-first X' Y Z (μ ∘∙ (h ⋀→∙ idfun∙ Y))
  natural = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p y →
    P.value 1 y (fst (Ω→ h) p)
    ∙ sym (cong (λ f → fst f p) (Ω→∘∙ (P.fixed-right y) h))
    ∙ cong (λ f → fst (Ω→ f) p) (fixed y)
    ∙ sym (Q.value 1 y p)
