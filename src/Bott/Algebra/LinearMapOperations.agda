{-# OPTIONS --safe --cubical #-}
module Bott.Algebra.LinearMapOperations where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

module _ {ℓ : Level} {R : Ring ℓ} {M N : LeftModule R ℓ} where
  asGroupHom : LeftModuleHom M N
    → AbGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N)
  fst (asGroupHom f) = fst f
  snd (asGroupHom f) = makeIsGroupHom (IsLeftModuleHom.pres+ (snd f))

  fromGroupHom : (f : AbGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N))
    → ((r : fst R) (x : fst M) → fst f (LeftModuleStr._⋆_ (snd M) r x)
        ≡ LeftModuleStr._⋆_ (snd N) r (fst f x))
    → LeftModuleHom M N
  fst (fromGroupHom f linear) = fst f
  snd (fromGroupHom f linear) .IsLeftModuleHom.pres0 = IsGroupHom.pres1 (snd f)
  snd (fromGroupHom f linear) .IsLeftModuleHom.pres+ = IsGroupHom.pres· (snd f)
  snd (fromGroupHom f linear) .IsLeftModuleHom.pres- = IsGroupHom.presinv (snd f)
  snd (fromGroupHom f linear) .IsLeftModuleHom.pres⋆ = linear

  addHom : LeftModuleHom M N → LeftModuleHom M N → LeftModuleHom M N
  addHom f g = fromGroupHom
    (addGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N) (asGroupHom f) (asGroupHom g))
    (λ r x → cong₂ P._+_ (IsLeftModuleHom.pres⋆ (snd f) r x)
      (IsLeftModuleHom.pres⋆ (snd g) r x)
      ∙ sym (P.⋆DistR+ r (fst f x) (fst g x)))
    where module P = LeftModuleStr (snd N)

  zeroHom : LeftModuleHom M N
  zeroHom = fromGroupHom trivGroupHom
    (λ r x → sym (ModuleTheory.⋆AnnihilR R N r))
