{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionFiberPasting where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws
  using (lUnit; rUnit; assoc; lCancel; rCancel; cong-∙)
open import Cubical.Foundations.Path using (compPathR→PathP)
open import Cubical.Data.Sigma using (ΣPathP)

action : {A B : Pointed₀} (f : A →∙ B) {a : typ A}
  → a ≡ pt A → fst f a ≡ pt B
action f p = cong (fst f) p ∙ snd f

action-compose : {A B C : Pointed₀} (f : A →∙ B) (g : B →∙ C)
  {a : typ A} (p : a ≡ pt A)
  → action (g ∘∙ f) p ≡ action g (action f p)
action-compose f g p = assoc _ _ _
  ∙ cong (_∙ snd g) (sym (cong-∙ (fst g) (cong (fst f) p) (snd f)))

action-prefix : {A B : Pointed₀} (f : A →∙ B)
  {a b : typ A} (p : a ≡ b) (q : b ≡ pt A)
  → action f (p ∙ q) ≡ cong (fst f) p ∙ action f q
action-prefix f p q = cong (_∙ snd f) (cong-∙ (fst f) p q)
  ∙ sym (assoc _ _ _)

action-path : {A B : Pointed₀} {f g : A →∙ B} (h : f ≡ g)
  {a : typ A} (p : a ≡ pt A)
  → action f p ≡ (λ t → fst (h t) a) ∙ action g p
action-path {f = f} h {a} p = J
  (λ g h → action f p ≡ (λ t → fst (h t) a) ∙ action g p)
  (lUnit (action f p)) h

cancel-left-tail : {X : Type} {x y z : X}
  (p : x ≡ y) (r : y ≡ z) → sym p ∙ (p ∙ r) ≡ r
cancel-left-tail p r = assoc _ _ _
  ∙ cong (_∙ r) (lCancel p) ∙ sym (lUnit r)

cancel-right-tail : {X : Type} {x y z : X}
  (p : x ≡ y) (r : x ≡ z) → p ∙ (sym p ∙ r) ≡ r
cancel-right-tail p r = assoc _ _ _
  ∙ cong (_∙ r) (rCancel p) ∙ sym (lUnit r)

-- The path algebra used by the actual relative pairing.  The middle
-- face d and its reverse both remain visible before cancellation.
cancel-pasted : {X : Type} {x y z w v : X}
  (e : x ≡ y) (d : y ≡ z) (f : w ≡ z) (r : y ≡ v)
  → (e ∙ d ∙ sym f) ∙ (f ∙ sym d ∙ r) ≡ e ∙ r
cancel-pasted e d f r = sym (assoc _ _ _)
  ∙ cong (e ∙_) (sym (assoc _ _ _))
  ∙ cong (λ t → e ∙ d ∙ t) (cancel-left-tail f (sym d ∙ r))
  ∙ cong (e ∙_) (cancel-right-tail d r)

fiber-path : {A B : Type} (f : A → B) {b : B}
  {x y : A} {p : f x ≡ b} {q : f y ≡ b}
  (h : x ≡ y) → p ≡ cong f h ∙ q
  → Path (fiber f b) (x , p) (y , q)
fiber-path f {q = q} h c = ΣPathP
  (h , compPathR→PathP (c ∙ cong (cong f h ∙_) (rUnit q)))

cong-seven : {X Y : Type} (f : X → Y)
  {x₀ x₁ x₂ x₃ x₄ x₅ x₆ x₇ : X}
  (p₁ : x₀ ≡ x₁) (p₂ : x₁ ≡ x₂) (p₃ : x₂ ≡ x₃)
  (p₄ : x₃ ≡ x₄) (p₅ : x₄ ≡ x₅) (p₆ : x₅ ≡ x₆) (p₇ : x₆ ≡ x₇)
  → cong f (p₁ ∙ p₂ ∙ p₃ ∙ p₄ ∙ p₅ ∙ p₆ ∙ p₇)
    ≡ cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ cong f p₄
      ∙ cong f p₅ ∙ cong f p₆ ∙ cong f p₇
cong-seven f p₁ p₂ p₃ p₄ p₅ p₆ p₇ = cong-∙ f p₁ _
  ∙ cong (cong f p₁ ∙_) (cong-∙ f p₂ _)
  ∙ cong (λ t → cong f p₁ ∙ cong f p₂ ∙ t) (cong-∙ f p₃ _)
  ∙ cong (λ t → cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ t) (cong-∙ f p₄ _)
  ∙ cong (λ t → cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ cong f p₄ ∙ t)
      (cong-∙ f p₅ _)
  ∙ cong (λ t → cong f p₁ ∙ cong f p₂ ∙ cong f p₃ ∙ cong f p₄ ∙ cong f p₅ ∙ t)
      (cong-∙ f p₆ p₇)

units-seven : {X : Type} {x y z w : X}
  (e : x ≡ y) (d : y ≡ z) (f : z ≡ w)
  → refl ∙ e ∙ refl ∙ d ∙ refl ∙ f ∙ refl ≡ e ∙ d ∙ f
units-seven e d f = sym (lUnit _)
  ∙ cong (e ∙_) (sym (lUnit _))
  ∙ cong (λ t → e ∙ d ∙ t) (sym (lUnit _) ∙ sym (rUnit f))

-- Underlying fiber paths for a fully supplied cube.  The pointed
-- application uses homogeneous target fibers to preserve a basepoint.
module Pairing {U V W T C₁ C₀ : Pointed₀}
  (av : U →∙ V) (bh : U →∙ W)
  (α : V →∙ T) (β : W →∙ T)
  (μ₁₀ : V →∙ C₁) (μ₀₁ : W →∙ C₁) (μ₀₀ : T →∙ C₀)
  (s : C₁ →∙ C₀)
  (δ : α ∘∙ av ≡ β ∘∙ bh)
  (e₁₀ : s ∘∙ μ₁₀ ≡ μ₀₀ ∘∙ α)
  (e₀₁ : s ∘∙ μ₀₁ ≡ μ₀₀ ∘∙ β)
  (H : μ₁₀ ∘∙ av ≡ μ₀₁ ∘∙ bh)
  (cube : (a : typ U)
    → cong (fst s) (λ t → fst (H t) a)
      ≡ (λ t → fst (e₁₀ t) (fst av a))
        ∙ cong (fst μ₀₀) (λ t → fst (δ t) a)
        ∙ sym (λ t → fst (e₀₁ t) (fst bh a))) where

  left-value : (a : typ U) (p : fst av a ≡ pt V)
    → typ (fiber∙ s)
  left-value a p = fst μ₁₀ (fst av a) , action s (action μ₁₀ p)

  right-value : (a : typ U) (p : fst av a ≡ pt V)
    → typ (fiber∙ s)
  right-value a p = fst μ₀₁ (fst bh a) ,
    (λ t → fst (e₀₁ t) (fst bh a))
      ∙ action μ₀₀ (sym (λ t → fst (δ t) a) ∙ action α p)

  paste : (a : typ U) (p : fst av a ≡ pt V)
    → left-value a p ≡ right-value a p
  paste a p = fiber-path (fst s) (λ t → fst (H t) a) relation
    where
    e = λ t → fst (e₁₀ t) (fst av a)
    d = cong (fst μ₀₀) (λ t → fst (δ t) a)
    f = λ t → fst (e₀₁ t) (fst bh a)
    r = action μ₀₀ (action α p)

    left-normal : snd (left-value a p) ≡ e ∙ r
    left-normal = sym (action-compose μ₁₀ s p)
      ∙ action-path e₁₀ p
      ∙ cong (e ∙_) (action-compose α μ₀₀ p)

    right-normal : snd (right-value a p) ≡ f ∙ sym d ∙ r
    right-normal = cong (f ∙_)
      (action-prefix μ₀₀ (sym (λ t → fst (δ t) a)) (action α p))

    relation : snd (left-value a p)
      ≡ cong (fst s) (λ t → fst (H t) a) ∙ snd (right-value a p)
    relation = left-normal ∙ sym
      (cong₂ _∙_ (cube a) right-normal ∙ cancel-pasted e d f r)
