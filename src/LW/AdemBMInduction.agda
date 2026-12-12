{-# OPTIONS --safe #-}
module LW.AdemBMInduction where

open import Cubical.Foundations.Prelude

infixr 30 _∙ᵒ_
opaque
  _∙ᵒ_ : ∀ {ℓ} {A : Type ℓ} {x y z : A} → x ≡ y → y ≡ z → x ≡ z
  p ∙ᵒ q = p ∙ q

  additive-Cartan-step : ∀ {ℓ} (A B C D : Type ℓ)
    (F : A → C) (G : B → D) (add : B → B → B) (add' : D → D → D)
    (grow : A → B) (grow' : C → D)
    (additive : (x y : B) → G (add x y) ≡ add' (G x) (G y))
    (cartan : (x : A) → G (grow x) ≡ grow' (F x))
    (a : A) (b : C) (c : B) (d : D) → F a ≡ b → G c ≡ d
    → G (add (grow a) c) ≡ add' (grow' b) d
  additive-Cartan-step A B C D F G add add' grow grow' additive cartan a b c d p q =
    additive (grow a) c ∙ cong₂ add' (cartan a ∙ cong grow' p) q

opaque
  map-path : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B) {x y : A}
    → x ≡ y → f x ≡ f y
  map-path f p = cong f p

  view-step : ∀ {ℓ} (A B : Type ℓ) (f : A → B) (add : B → B → B)
    (a a' : A) (b r r' : B)
    → a ≡ a' → r ≡ add (f a) b → r ≡ r' → r' ≡ add (f a') b
  view-step A B f add a a' b r r' p q s = sym s ∙ q ∙ cong (λ a → add (f a) b) p
