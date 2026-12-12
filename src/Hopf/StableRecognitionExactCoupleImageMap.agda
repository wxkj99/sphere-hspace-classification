{-# OPTIONS --safe #-}
module Hopf.StableRecognitionExactCoupleImageMap where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionExactCoupleImage

module OnSquare {ℓ : Level} {R : Ring ℓ} {A B A' B' : LeftModule R ℓ}
  (f : LeftModuleHom A B) (g : LeftModuleHom A' B')
  (source : LeftModuleHom A A') (target : LeftModuleHom B B')
  (square : ∀ x → fst target (fst f x) ≡ fst g (fst source x)) where
  module S = Image f
  module T = Image g
  private
    module t = IsLeftModuleHom (snd target)

  map : LeftModuleHom S.image-module T.image-module
  fst map (x , hx) = fst target x , PT.map
    (λ { (a , preimage) → fst source a , (sym (square a) ∙ cong (fst target) preimage) }) hx
  snd map .IsLeftModuleHom.pres0 = T.path t.pres0
  snd map .IsLeftModuleHom.pres+ x y = T.path (t.pres+ (fst x) (fst y))
  snd map .IsLeftModuleHom.pres- x = T.path (t.pres- (fst x))
  snd map .IsLeftModuleHom.pres⋆ r x = T.path (t.pres⋆ r (fst x))

  on-image : ∀ x → fst map (fst S.factor x) ≡ fst T.factor (fst source x)
  on-image x = T.path (square x)
