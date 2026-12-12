{-# OPTIONS --safe --cubical #-}
module Bott.Algebra.LinearMapDifference where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Bott.Algebra.TwoTermModule
open import Bott.Algebra.LinearMapOperations

module _ {ℓ : Level} {R : Ring ℓ} {M N : LeftModule R ℓ} where
  linear-hom-set : isSet (LeftModuleHom M N)
  linear-hom-set = isSetΣ (isSetΠ (λ _ → LeftModuleStr.is-set (snd N)))
    (λ f → isProp→isSet (isPropModuleHom f))

  negateHom : LeftModuleHom M N → LeftModuleHom M N
  negateHom f = fromGroupHom
    (negGroupHom (LeftModule→AbGroup M) (LeftModule→AbGroup N) (asGroupHom f))
    (λ r x → cong P.-_ (IsLeftModuleHom.pres⋆ (snd f) r x)
      ∙ sym (IsGroupHom.presinv (snd (scale-hom r)) (fst f x)))
    where
    module P = LeftModuleStr (snd N)
    scale-hom : fst R → AbGroupHom (LeftModule→AbGroup N) (LeftModule→AbGroup N)
    fst (scale-hom r) = P._⋆_ r
    snd (scale-hom r) = makeIsGroupHom (P.⋆DistR+ r)

  subtractHom : LeftModuleHom M N → LeftModuleHom M N → LeftModuleHom M N
  subtractHom f g = addHom f (negateHom g)

module _ {ℓ : Level} {R : Ring ℓ} (N : LeftModule R ℓ) where
  private module N = LeftModuleStr (snd N)

  subtract-reassemble : (x y : fst N) → N._+_ (N._+_ x (N.- y)) y ≡ x
  subtract-reassemble x y = sym (N.+Assoc x (N.- y) y)
    ∙ cong (N._+_ x) (N.+InvL y) ∙ N.+IdR x
