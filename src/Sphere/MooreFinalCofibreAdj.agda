{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreFinalCofibreAdj where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv.HalfAdjoint using (congIso)
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.SmashProduct.Base

opaque
  smash-homogeneous-path-ext : {A X Y : Pointed₀}
    (hom : isHomogeneous Y) {g h : (A ⋀∙ X) →∙ Y}
    (p q : g ≡ h)
    → ((a : typ A) (x : typ X)
        → cong (λ s → fst s (inr (a , x))) p
          ≡ cong (λ s → fst s (inr (a , x))) q)
    → p ≡ q
  smash-homogeneous-path-ext {A} {X} {Y} hom p q r =
    sym (Iso.ret (congIso SmashAdjIso) p)
    ∙ cong (Iso.inv (congIso SmashAdjIso)) outer
    ∙ Iso.ret (congIso SmashAdjIso) q
    where
    inner : (a : typ A)
      → cong (λ s → fst (Iso.fun SmashAdjIso s) a) p
        ≡ cong (λ s → fst (Iso.fun SmashAdjIso s) a) q
    inner a = →∙Homogeneous≡Path hom
      (cong (λ s → fst (Iso.fun SmashAdjIso s) a) p)
      (cong (λ s → fst (Iso.fun SmashAdjIso s) a) q)
      (λ j i x → r a x j i)

    outer : cong (Iso.fun SmashAdjIso) p ≡ cong (Iso.fun SmashAdjIso) q
    outer = →∙Homogeneous≡Path (isHomogeneous→∙ hom)
      (cong (Iso.fun SmashAdjIso) p) (cong (Iso.fun SmashAdjIso) q)
      (λ j i a → inner a j i)

  smash-uncurry-precompose : {A B X Y : Pointed₀}
    (f : A →∙ B) (g : B →∙ (X →∙ Y ∙))
    → Iso.inv SmashAdjIso (g ∘∙ f)
      ≡ Iso.inv SmashAdjIso g ∘∙ (f ⋀→∙ idfun∙ X)
  smash-uncurry-precompose {A} {B} {X} {Y} f g =
    ΣPathP (funExt (⋀-fun≡ _ _ refl (λ ax → refl)
      (λ a → flipSquare
        (cong (cong u) (rUnit (push (inl (fst f a))))))
      (λ x → flipSquare
        (cong sym (cong-∙ (λ h → fst h x)
            (cong (fst g) (snd f)) (snd g))
        ∙ symDistr (cong (λ h → fst h x) (cong (fst g) (snd f)))
                   (cong (λ h → fst h x) (snd g))
        ∙ sym (cong-∙ u (push (inr x))
            (λ i → inr (snd f (~ i) , x))))))
      , rUnit refl)
    where
    u : B ⋀ X → typ Y
    u = fst (Iso.inv SmashAdjIso g)

  smash-uncurry-constant : (A X Y : Pointed₀)
    → Iso.inv SmashAdjIso (const∙ A (X →∙ Y ∙))
      ≡ const∙ (A ⋀∙ X) Y
  smash-uncurry-constant A X Y = ΣPathP
    (funExt (⋀-fun≡ _ _ refl (λ _ → refl)
      (λ _ → refl) (λ _ → refl)) , refl)

  smash-uncurry-precompose-β : {A B X Y : Pointed₀}
    (f : A →∙ B) (g : B →∙ (X →∙ Y ∙)) (a : typ A) (x : typ X)
    → cong (λ s → fst s (inr (a , x))) (smash-uncurry-precompose f g) ≡ refl
  smash-uncurry-precompose-β f g a x = refl

  smash-uncurry-constant-β : (A X Y : Pointed₀) (a : typ A) (x : typ X)
    → cong (λ s → fst s (inr (a , x))) (smash-uncurry-constant A X Y) ≡ refl
  smash-uncurry-constant-β A X Y a x = refl

  smash-curry-precompose-generic : {A B X Y : Pointed₀}
    (f : A →∙ B) (g : (B ⋀∙ X) →∙ Y)
    → Iso.fun SmashAdjIso (g ∘∙ (f ⋀→∙ idfun∙ X))
      ≡ Iso.fun SmashAdjIso g ∘∙ f
  smash-curry-precompose-generic {X = X} f g =
    cong (Iso.fun SmashAdjIso)
      (sym (cong (_∘∙ (f ⋀→∙ idfun∙ X)) (Iso.ret SmashAdjIso g))
        ∙ sym (smash-uncurry-precompose f (Iso.fun SmashAdjIso g)))
      ∙ Iso.sec SmashAdjIso (Iso.fun SmashAdjIso g ∘∙ f)

  smash-curry-constant-generic : (A X Y : Pointed₀)
    → Iso.fun SmashAdjIso (const∙ (A ⋀∙ X) Y)
      ≡ const∙ A (X →∙ Y ∙)
  smash-curry-constant-generic A X Y =
    cong (Iso.fun SmashAdjIso) (sym (smash-uncurry-constant A X Y))
      ∙ Iso.sec SmashAdjIso (const∙ A (X →∙ Y ∙))
