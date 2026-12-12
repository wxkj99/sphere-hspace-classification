{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopSecondNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionSmashLoopSecond as Second

module Post (X Y Z W : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (h : Z →∙ W) (homogeneous : isHomogeneous W) where
  private
    module P = Mapping.Smash X Y Z μ
    module Q = Mapping.Smash X Y W (h ∘∙ μ)

  fixed : (x : typ X) → h ∘∙ fst P.curried x ≡ fst Q.curried x
  fixed x = →∙Homogeneous≡ homogeneous refl

  natural : Ω→ h ∘∙ Second.At.loop-second X Y Z μ
    ≡ Second.At.loop-second X Y W (h ∘∙ μ)
  natural = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x p →
    sym (cong (λ f → fst f p) (Ω→∘∙ h (fst P.curried x)))
    ∙ cong (λ f → fst (Ω→ f) p) (fixed x)

module Left (X X' Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (h : X' →∙ X) (homogeneous : isHomogeneous Z) where
  private
    module P = Mapping.Smash X Y Z μ
    module Q = Mapping.Smash X' Y Z (μ ∘∙ (h ⋀→∙ idfun∙ Y))

  fixed : (x : typ X') → fst P.curried (fst h x) ≡ fst Q.curried x
  fixed x = →∙Homogeneous≡ homogeneous refl

  natural : Second.At.loop-second X Y Z μ ∘∙ (h ⋀→∙ idfun∙ (Ω Y))
    ≡ Second.At.loop-second X' Y Z (μ ∘∙ (h ⋀→∙ idfun∙ Y))
  natural = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x p →
    cong (λ f → fst (Ω→ f) p) (fixed x)

module Right (X Y Y' Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (h : Y' →∙ Y) (homogeneous : isHomogeneous Z) where
  private
    module P = Mapping.Smash X Y Z μ
    module Q = Mapping.Smash X Y' Z (μ ∘∙ (idfun∙ X ⋀→∙ h))

  fixed : (x : typ X) → fst P.curried x ∘∙ h ≡ fst Q.curried x
  fixed x = →∙Homogeneous≡ homogeneous refl

  natural : Second.At.loop-second X Y Z μ ∘∙ (idfun∙ X ⋀→∙ Ω→ h)
    ≡ Second.At.loop-second X Y' Z (μ ∘∙ (idfun∙ X ⋀→∙ h))
  natural = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x p →
    sym (cong (λ f → fst f p) (Ω→∘∙ (fst P.curried x) h))
    ∙ cong (λ f → fst (Ω→ f) p) (fixed x)
