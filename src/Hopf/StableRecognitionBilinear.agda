{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBilinear where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.Group
open import Bott.Algebra.LinearMapDifference using (negateHom)

record Bilinear {ℓ : Level} {R : Ring ℓ} (A B C : LeftModule R ℓ) : Type ℓ where
  field
    value : fst A → fst B → fst C
    left : (y : fst B) → IsLeftModuleHom (snd A) (λ x → value x y) (snd C)
    right : (x : fst A) → IsLeftModuleHom (snd B) (value x) (snd C)

  left-map : fst B → LeftModuleHom A C
  left-map y = (λ x → value x y) , left y

  right-map : fst A → LeftModuleHom B C
  right-map x = value x , right x

sign : ∀ {ℓ} {R : Ring ℓ} (negative : Bool) (A : LeftModule R ℓ) → LeftModuleHom A A
sign false A = idLeftModuleHom A
sign true A = negateHom (idLeftModuleHom A)

sign-square : ∀ {ℓ} {R : Ring ℓ} (negative : Bool) (A : LeftModule R ℓ) (x : fst A)
  → fst (sign negative A) (fst (sign negative A) x) ≡ x
sign-square false A x = refl
sign-square true A x = GroupTheory.invInv (LeftModule→Group A) x

sign-natural : ∀ {ℓ} {R : Ring ℓ} {A B : LeftModule R ℓ}
  (negative : Bool) (f : LeftModuleHom A B) (x : fst A)
  → fst f (fst (sign negative A) x) ≡ fst (sign negative B) (fst f x)
sign-natural false f x = refl
sign-natural true f x = IsLeftModuleHom.pres- (snd f) x
