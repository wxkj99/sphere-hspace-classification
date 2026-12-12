{-# OPTIONS --safe #-}
module Hopf.StableRecognitionExactCoupleImage where

-- Actual images of module maps. Descent out of the image uses the
-- propositionally truncated preimage together with a proved constant
-- value in a set; it does not select a preimage.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Functions.Surjection
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT

module Image {ℓ : Level} {R : Ring ℓ} {M N : LeftModule R ℓ}
  (f : LeftModuleHom M N) where
  private
    module M = LeftModuleStr (snd M)
    module N = LeftModuleStr (snd N)
    module f = IsLeftModuleHom (snd f)

  Image : Type ℓ
  Image = Σ[ y ∈ fst N ] PT.∥ fiber (fst f) y ∥₁

  is-set : isSet Image
  is-set = isSetΣSndProp N.is-set (λ _ → PT.isPropPropTrunc)

  path : {x y : Image} → fst x ≡ fst y → x ≡ y
  path = Σ≡Prop (λ _ → PT.isPropPropTrunc)

  image-zero : Image
  image-zero = N.0m , PT.∣ M.0m , f.pres0 ∣₁

  image-add : Image → Image → Image
  image-add (x , hx) (y , hy) = N._+_ x y , PT.map2
    (λ { (a , p) (b , q) → M._+_ a b , (f.pres+ a b ∙ cong₂ N._+_ p q) }) hx hy

  image-neg : Image → Image
  image-neg (x , hx) = N.- x , PT.map
    (λ { (a , p) → M.- a , (f.pres- a ∙ cong N.-_ p) }) hx

  image-scale : fst R → Image → Image
  image-scale r (x , hx) = N._⋆_ r x , PT.map
    (λ { (a , p) → M._⋆_ r a , (f.pres⋆ r a ∙ cong (N._⋆_ r) p) }) hx

  image-module : LeftModule R ℓ
  fst image-module = Image
  snd image-module .LeftModuleStr.0m = image-zero
  snd image-module .LeftModuleStr._+_ = image-add
  snd image-module .LeftModuleStr.-_ = image-neg
  snd image-module .LeftModuleStr._⋆_ = image-scale
  snd image-module .LeftModuleStr.isLeftModule = makeIsLeftModule is-set
    (λ x y z → path (N.+Assoc (fst x) (fst y) (fst z)))
    (λ x → path (N.+IdR (fst x)))
    (λ x → path (N.+InvR (fst x)))
    (λ x y → path (N.+Comm (fst x) (fst y)))
    (λ r s x → path (N.⋆Assoc r s (fst x)))
    (λ r x y → path (N.⋆DistR+ r (fst x) (fst y)))
    (λ r s x → path (N.⋆DistL+ r s (fst x)))
    (λ x → path (N.⋆IdL (fst x)))

  inclusion : LeftModuleHom image-module N
  fst inclusion = fst
  snd inclusion .IsLeftModuleHom.pres0 = refl
  snd inclusion .IsLeftModuleHom.pres+ x y = refl
  snd inclusion .IsLeftModuleHom.pres- x = refl
  snd inclusion .IsLeftModuleHom.pres⋆ r x = refl

  factor : LeftModuleHom M image-module
  fst factor x = fst f x , PT.∣ x , refl ∣₁
  snd factor .IsLeftModuleHom.pres0 = path f.pres0
  snd factor .IsLeftModuleHom.pres+ x y = path (f.pres+ x y)
  snd factor .IsLeftModuleHom.pres- x = path (f.pres- x)
  snd factor .IsLeftModuleHom.pres⋆ r x = path (f.pres⋆ r x)

  onto : isSurjection (fst factor)
  onto (y , hy) = PT.map (λ { (x , p) → x , path p }) hy

  elimProp : ∀ {ℓ'} {P : Image → Type ℓ'} → (∀ x → isProp (P x))
    → (∀ x → P (fst factor x)) → ∀ y → P y
  elimProp {P = P} prop rep (y , hy) = PT.rec (prop (y , hy))
    (λ { (x , p) → subst P (path p) (rep x) }) hy

  elimProp2 : ∀ {ℓ'} {P : Image → Image → Type ℓ'} → (∀ x y → isProp (P x y))
    → (∀ x y → P (fst factor x) (fst factor y)) → ∀ x y → P x y
  elimProp2 prop rep = elimProp (λ x → isPropΠ (prop x))
    (λ x → elimProp (prop (fst factor x)) (rep x))

  descend : ∀ {ℓ'} {A : Type ℓ'} → isSet A → (h : fst M → A)
    → (∀ x y → fst f x ≡ fst f y → h x ≡ h y) → Image → A
  descend setA h constant (y , hy) = PT.rec→Set setA
    (λ x → h (fst x))
    (λ x z → constant (fst x) (fst z) (snd x ∙ sym (snd z))) hy

  descend-on : ∀ {ℓ'} {A : Type ℓ'} (setA : isSet A) (h : fst M → A)
    (constant : ∀ x y → fst f x ≡ fst f y → h x ≡ h y) (x : fst M)
    → descend setA h constant (fst factor x) ≡ h x
  descend-on setA h constant x = refl

  descendHom : {P : LeftModule R ℓ} (h : LeftModuleHom M P)
    → (∀ x y → fst f x ≡ fst f y → fst h x ≡ fst h y)
    → LeftModuleHom image-module P
  descendHom {P} h constant = value , record
    { pres0 = sym (cong value (IsLeftModuleHom.pres0 (snd factor))) ∙ h.pres0
    ; pres+ = elimProp2 (λ _ _ → P.is-set _ _) (λ x y →
        sym (cong value (IsLeftModuleHom.pres+ (snd factor) x y)) ∙ h.pres+ x y)
    ; pres- = elimProp (λ _ → P.is-set _ _) (λ x →
        sym (cong value (IsLeftModuleHom.pres- (snd factor) x)) ∙ h.pres- x)
    ; pres⋆ = λ r → elimProp (λ _ → P.is-set _ _) (λ x →
        sym (cong value (IsLeftModuleHom.pres⋆ (snd factor) r x)) ∙ h.pres⋆ r x)
    }
    where
    module P = LeftModuleStr (snd P)
    module h = IsLeftModuleHom (snd h)
    value : Image → fst P
    value = descend P.is-set (fst h) constant
