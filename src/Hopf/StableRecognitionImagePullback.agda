{-# OPTIONS --safe #-}
module Hopf.StableRecognitionImagePullback where

-- The actual inverse image of the actual image of a linear map.
-- Membership retains only the mere existence of a lift; no lift is chosen.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.PropositionalTruncation as PT

module Pullback {ℓ : Level} {R : Ring ℓ}
  {A B E : LeftModule R ℓ}
  (i : LeftModuleHom A B) (k : LeftModuleHom E B) where
  private
    module A = LeftModuleStr (snd A)
    module B = LeftModuleStr (snd B)
    module E = LeftModuleStr (snd E)
    module i = IsLeftModuleHom (snd i)
    module k = IsLeftModuleHom (snd k)

  Carrier : Type ℓ
  Carrier = Σ[ x ∈ fst E ] PT.∥ fiber (fst i) (fst k x) ∥₁

  is-set : isSet Carrier
  is-set = isSetΣSndProp E.is-set (λ _ → PT.isPropPropTrunc)

  path : {x y : Carrier} → fst x ≡ fst y → x ≡ y
  path = Σ≡Prop (λ _ → PT.isPropPropTrunc)

  zero : Carrier
  zero = E.0m , PT.∣ A.0m , i.pres0 ∙ sym k.pres0 ∣₁

  add : Carrier → Carrier → Carrier
  add (x , hx) (y , hy) = E._+_ x y , PT.map2
    (λ { (a , p) (b , q) → A._+_ a b ,
      i.pres+ a b ∙ cong₂ B._+_ p q ∙ sym (k.pres+ x y) }) hx hy

  neg : Carrier → Carrier
  neg (x , hx) = E.- x , PT.map
    (λ { (a , p) → A.- a , i.pres- a ∙ cong B.-_ p ∙ sym (k.pres- x) }) hx

  scale : fst R → Carrier → Carrier
  scale r (x , hx) = E._⋆_ r x , PT.map
    (λ { (a , p) → A._⋆_ r a ,
      i.pres⋆ r a ∙ cong (B._⋆_ r) p ∙ sym (k.pres⋆ r x) }) hx

  module-of : LeftModule R ℓ
  fst module-of = Carrier
  snd module-of .LeftModuleStr.0m = zero
  snd module-of .LeftModuleStr._+_ = add
  snd module-of .LeftModuleStr.-_ = neg
  snd module-of .LeftModuleStr._⋆_ = scale
  snd module-of .LeftModuleStr.isLeftModule = makeIsLeftModule is-set
    (λ x y z → path (E.+Assoc (fst x) (fst y) (fst z)))
    (λ x → path (E.+IdR (fst x)))
    (λ x → path (E.+InvR (fst x)))
    (λ x y → path (E.+Comm (fst x) (fst y)))
    (λ r s x → path (E.⋆Assoc r s (fst x)))
    (λ r x y → path (E.⋆DistR+ r (fst x) (fst y)))
    (λ r s x → path (E.⋆DistL+ r s (fst x)))
    (λ x → path (E.⋆IdL (fst x)))

  inclusion : LeftModuleHom module-of E
  fst inclusion = fst
  snd inclusion .IsLeftModuleHom.pres0 = refl
  snd inclusion .IsLeftModuleHom.pres+ x y = refl
  snd inclusion .IsLeftModuleHom.pres- x = refl
  snd inclusion .IsLeftModuleHom.pres⋆ r x = refl

  restrict : {L : LeftModule R ℓ} (u : LeftModuleHom L E)
    → (∀ x → PT.∥ fiber (fst i) (fst k (fst u x)) ∥₁)
    → LeftModuleHom L module-of
  fst (restrict u lifts) x = fst u x , lifts x
  snd (restrict u lifts) .IsLeftModuleHom.pres0 =
    path (IsLeftModuleHom.pres0 (snd u))
  snd (restrict u lifts) .IsLeftModuleHom.pres+ x y =
    path (IsLeftModuleHom.pres+ (snd u) x y)
  snd (restrict u lifts) .IsLeftModuleHom.pres- x =
    path (IsLeftModuleHom.pres- (snd u) x)
  snd (restrict u lifts) .IsLeftModuleHom.pres⋆ r x =
    path (IsLeftModuleHom.pres⋆ (snd u) r x)
