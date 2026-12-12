{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPathFunctorComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isContr→isOfHLevel)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; assoc; cong-∙)

action : {X Y : Type} (f : X → Y) {x y : X} → x ≡ y → f x ≡ f y
action f p = refl ∙ (cong f p ∙ refl)

normal : {X Y : Type} (f : X → Y) {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → action f (p ∙ q) ≡ cong f p ∙ cong f q
normal f p q = sym (lUnit _) ∙ sym (rUnit _) ∙ cong-∙ f p q

private
  five : {X : Type} {a b c d e f : X}
    (p : a ≡ b) (q : b ≡ c) (r : c ≡ d) (s : d ≡ e) (t : e ≡ f)
    → (p ∙ q) ∙ (r ∙ (s ∙ t)) ≡ p ∙ ((q ∙ (r ∙ s)) ∙ t)
  five p q r s t = sym (assoc p q (r ∙ (s ∙ t)))
    ∙ cong (p ∙_) (cong (q ∙_) (assoc r s t) ∙ assoc q (r ∙ s) t)

composition : {X Y Z : Type} (f : X → Y) (g : Y → Z) {x y : X} (p : x ≡ y)
  → action (λ x → g (f x)) p ≡ action g (action f p)
composition f g p =
    (λ i → rUnit refl i ∙ (cong (λ x → g (f x)) p ∙ rUnit refl i))
  ∙ five refl refl (cong g (cong f p)) refl refl
  ∙ cong (λ q → refl ∙ (q ∙ refl))
    (sym (cong-∙ g refl (cong f p ∙ refl)
      ∙ cong (refl ∙_) (cong-∙ g (cong f p) refl)))

left : {X Y Z : Type} (f : X → Y) (g : Y → Z) {x y z : X} (p : x ≡ y) (q : y ≡ z)
  → action (λ x → g (f x)) (p ∙ q) ≡ cong (λ x → g (f x)) p ∙ cong (λ x → g (f x)) q
left f g p q = composition f g (p ∙ q)
  ∙ (cong (action g) (normal f p q) ∙ normal g (cong f p) (cong f q))

