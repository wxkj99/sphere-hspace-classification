{-# OPTIONS --safe #-}
module Hopf.StableRecognitionSurjectiveDescent where

-- Descent through a genuine surjection. A representative is never
-- chosen: image descent uses PT.rec→Set after constant values are proved.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Bott.Algebra.LinearMapDifference using (subtract-reassemble)
open import Hopf.StableRecognitionExactCoupleImage

module Cover {ℓ : Level} {R : Ring ℓ} {A B : LeftModule R ℓ}
  (f : LeftModuleHom A B) (onto : isSurjection (fst f)) where
  module I = Image f

  image-section : LeftModuleHom B I.image-module
  fst image-section x = x , onto x
  snd image-section .IsLeftModuleHom.pres0 = I.path refl
  snd image-section .IsLeftModuleHom.pres+ x y = I.path refl
  snd image-section .IsLeftModuleHom.pres- x = I.path refl
  snd image-section .IsLeftModuleHom.pres⋆ r x = I.path refl

  elimProp : ∀ {ℓ'} {P : fst B → Type ℓ'} → (∀ x → isProp (P x))
    → (∀ x → P (fst f x)) → ∀ y → P y
  elimProp {P = P} prop on y = PT.rec (prop y)
    (λ { (x , p) → subst P p (on x) }) (onto y)

  module Linear {C : LeftModule R ℓ} (h : LeftModuleHom A C)
    (kill-kernel : ∀ x → fst f x ≡ LeftModuleStr.0m (snd B)
      → fst h x ≡ LeftModuleStr.0m (snd C)) where
    private
      module A = LeftModuleStr (snd A)
      module B = LeftModuleStr (snd B)
      module C = LeftModuleStr (snd C)
      module f = IsLeftModuleHom (snd f)
      module h = IsLeftModuleHom (snd h)

    constant : ∀ x y → fst f x ≡ fst f y → fst h x ≡ fst h y
    constant x y same = sym (subtract-reassemble C (fst h x) (fst h y))
      ∙ cong (λ z → C._+_ z (fst h y))
          (sym (h.pres+ x (A.- y) ∙ cong (C._+_ (fst h x)) (h.pres- y)))
      ∙ cong (λ z → C._+_ z (fst h y)) (kill-kernel (A._+_ x (A.- y)) zero-difference)
      ∙ C.+IdL (fst h y)
      where
      zero-difference : fst f (A._+_ x (A.- y)) ≡ B.0m
      zero-difference = f.pres+ x (A.- y)
        ∙ cong₂ B._+_ same (f.pres- y) ∙ B.+InvR (fst f y)

    map : LeftModuleHom B C
    map = compLeftModuleHom image-section (I.descendHom h constant)

    on-representative : ∀ x → fst map (fst f x) ≡ fst h x
    on-representative x = cong (fst (I.descendHom h constant))
      (I.path {x = fst image-section (fst f x)} {y = fst I.factor x} refl)
