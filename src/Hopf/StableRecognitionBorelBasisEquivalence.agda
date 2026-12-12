{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelBasisEquivalence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Algebra.Module using (LeftModuleEquiv)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelGradedHomology using (freeModule; module-map)

module On {A B : Type} (e : Iso A B) where
  forward : Linear A B
  forward = extend (λ a → single (Iso.fun e a))

  backward : Linear B A
  backward = extend (λ b → single (Iso.inv e b))

  forward-basis : ∀ a → run forward (single a) ≡ single (Iso.fun e a)
  forward-basis = extend-single (λ a → single (Iso.fun e a))

  backward-basis : ∀ b → run backward (single b) ≡ single (Iso.inv e b)
  backward-basis = extend-single (λ b → single (Iso.inv e b))

  backward-forward : ∀ v → run backward (run forward v) ≡ v
  backward-forward = linear-ext (backward ∘L forward) idL λ a →
    cong (run backward) (forward-basis a) ∙ backward-basis (Iso.fun e a) ∙ cong single (Iso.ret e a)

  forward-backward : ∀ v → run forward (run backward v) ≡ v
  forward-backward = linear-ext (forward ∘L backward) idL λ b →
    cong (run forward) (backward-basis b) ∙ forward-basis (Iso.inv e b) ∙ cong single (Iso.sec e b)

  free-iso : Iso (F₂ A) (F₂ B)
  Iso.fun free-iso = run forward
  Iso.inv free-iso = run backward
  Iso.sec free-iso = forward-backward
  Iso.ret free-iso = backward-forward

  module-equivalence : LeftModuleEquiv (freeModule A) (freeModule B)
  fst module-equivalence = isoToEquiv free-iso
  snd module-equivalence = snd (module-map forward)

  forget-commutes : {C : Type} (f : A → C) (g : B → C)
    → (∀ a → g (Iso.fun e a) ≡ f a) → ∀ v
    → run (extend (λ b → single (g b))) (run forward v)
      ≡ run (extend (λ a → single (f a))) v
  forget-commutes f g same = linear-ext
    (extend (λ b → single (g b)) ∘L forward) (extend (λ a → single (f a)))
    (λ a → cong (run (extend (λ b → single (g b)))) (forward-basis a)
      ∙ extend-single (λ b → single (g b)) (Iso.fun e a) ∙ cong single (same a)
      ∙ sym (extend-single (λ a → single (f a)) a))
