{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSurjectiveBilinearDescent where

-- Bilinear products descend from actual long representative groups
-- once their two actual page kernels are annihilated after projection.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
import Hopf.StableRecognitionSurjectiveDescent as Descent

transpose : ∀ {ℓ} {R : Ring ℓ} {A B C : LeftModule R ℓ} → Bilinear A B C → Bilinear B A C
transpose m .Bilinear.value y x = Bilinear.value m x y
transpose m .Bilinear.left x = Bilinear.right m x
transpose m .Bilinear.right y = Bilinear.left m y

postcompose : ∀ {ℓ} {R : Ring ℓ} {A B C D : LeftModule R ℓ}
  → Bilinear A B C → LeftModuleHom C D → Bilinear A B D
postcompose m f .Bilinear.value x y = fst f (Bilinear.value m x y)
postcompose m f .Bilinear.left y = snd (compLeftModuleHom (Bilinear.left-map m y) f)
postcompose m f .Bilinear.right x = snd (compLeftModuleHom (Bilinear.right-map m x) f)

module Left {ℓ : Level} {R : Ring ℓ} {A A' B C : LeftModule R ℓ}
  (f : LeftModuleHom A A') (onto : isSurjection (fst f)) (m : Bilinear A B C)
  (kill : ∀ x → fst f x ≡ LeftModuleStr.0m (snd A')
    → ∀ y → Bilinear.value m x y ≡ LeftModuleStr.0m (snd C)) where
  module Cover = Descent.Cover f onto
  module At (y : fst B) = Cover.Linear (Bilinear.left-map m y) (λ x px → kill x px y)
  private
    module C = LeftModuleStr (snd C)
    module B = LeftModuleStr (snd B)

  value : fst A' → fst B → fst C
  value x y = fst (At.map y) x

  on-representative : ∀ x y → value (fst f x) y ≡ Bilinear.value m x y
  on-representative x y = At.on-representative y x

  product : Bilinear A' B C
  product .Bilinear.value = value
  product .Bilinear.left y = snd (At.map y)
  product .Bilinear.right x .IsLeftModuleHom.pres0 = Cover.elimProp
    (λ _ → C.is-set _ _)
    (λ a → on-representative a B.0m ∙ IsLeftModuleHom.pres0 (Bilinear.right m a)) x
  product .Bilinear.right x .IsLeftModuleHom.pres+ y z = Cover.elimProp
    (λ _ → C.is-set _ _)
    (λ a → on-representative a (B._+_ y z)
      ∙ IsLeftModuleHom.pres+ (Bilinear.right m a) y z
      ∙ cong₂ C._+_ (sym (on-representative a y)) (sym (on-representative a z))) x
  product .Bilinear.right x .IsLeftModuleHom.pres- y = Cover.elimProp
    (λ _ → C.is-set _ _)
    (λ a → on-representative a (B.- y) ∙ IsLeftModuleHom.pres- (Bilinear.right m a) y
      ∙ cong C.-_ (sym (on-representative a y))) x
  product .Bilinear.right x .IsLeftModuleHom.pres⋆ r y = Cover.elimProp
    (λ _ → C.is-set _ _)
    (λ a → on-representative a (B._⋆_ r y) ∙ IsLeftModuleHom.pres⋆ (Bilinear.right m a) r y
      ∙ cong (C._⋆_ r) (sym (on-representative a y))) x

module Both {ℓ : Level} {R : Ring ℓ} {A A' B B' C : LeftModule R ℓ}
  (f : LeftModuleHom A A') (f-onto : isSurjection (fst f))
  (g : LeftModuleHom B B') (g-onto : isSurjection (fst g))
  (m : Bilinear A B C)
  (left-kernel : ∀ x → fst f x ≡ LeftModuleStr.0m (snd A')
    → ∀ y → Bilinear.value m x y ≡ LeftModuleStr.0m (snd C))
  (right-kernel : ∀ y → fst g y ≡ LeftModuleStr.0m (snd B')
    → ∀ x → Bilinear.value m x y ≡ LeftModuleStr.0m (snd C)) where
  module First = Left f f-onto m left-kernel

  remaining-kernel : ∀ y → fst g y ≡ LeftModuleStr.0m (snd B')
    → ∀ x → First.value x y ≡ LeftModuleStr.0m (snd C)
  remaining-kernel y py = First.Cover.elimProp (λ _ → LeftModuleStr.is-set (snd C) _ _)
    (λ x → First.on-representative x y ∙ right-kernel y py x)

  module Second = Left g g-onto (transpose First.product) remaining-kernel

  product : Bilinear A' B' C
  product = transpose Second.product

  on-representatives : ∀ x y → Bilinear.value product (fst f x) (fst g y) ≡ Bilinear.value m x y
  on-representatives x y = Second.on-representative y (fst f x) ∙ First.on-representative x y
