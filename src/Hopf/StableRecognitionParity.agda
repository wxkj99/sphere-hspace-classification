{-# OPTIONS --safe #-}
module Hopf.StableRecognitionParity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.List.Properties using (++-unit-r; ++-assoc)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.Relation.Nullary using (Discrete; ¬_; yes; no)
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums

module Free (X : Type) where
  zeroF : F₂ X
  zeroF = Q.[ [] ]

  prepend : X → F₂ X → F₂ X
  prepend x = Q.rec Q.squash/ (λ xs → Q.[ x ∷ xs ])
    (λ _ _ p → Q.eq/ _ _ (under x p))

  prefix : List X → F₂ X → F₂ X
  prefix [] v = v
  prefix (x ∷ xs) v = prepend x (prefix xs v)

  prefix-on : (xs ys : List X) → prefix xs Q.[ ys ] ≡ Q.[ xs ++ ys ]
  prefix-on [] ys = refl
  prefix-on (x ∷ xs) ys = cong (prepend x) (prefix-on xs ys)

  private
    appendMove : ∀ {xs ys} → Move xs ys → (zs : List X) → Move (xs ++ zs) (ys ++ zs)
    appendMove (swap x y xs) zs = swap x y (xs ++ zs)
    appendMove (twice x xs) zs = twice x (xs ++ zs)
    appendMove (under x p) zs = under x (appendMove p zs)

    prefix-respects : (xs ys : List X) → Move xs ys → prefix xs ≡ prefix ys
    prefix-respects xs ys p = funExt (Q.elimProp (λ _ → Q.squash/ _ _) λ zs →
      prefix-on xs zs ∙ Q.eq/ _ _ (appendMove p zs) ∙ sym (prefix-on ys zs))

  infixl 6 _⊕F_
  _⊕F_ : F₂ X → F₂ X → F₂ X
  _⊕F_ = Q.rec (isSetΠ (λ _ → Q.squash/)) prefix prefix-respects

  add-on : (xs ys : List X) → Q.[ xs ] ⊕F Q.[ ys ] ≡ Q.[ xs ++ ys ]
  add-on = prefix-on

  opaque
    runit : (v : F₂ X) → v ⊕F zeroF ≡ v
    runit = Q.elimProp (λ _ → Q.squash/ _ _) λ xs →
      add-on xs [] ∙ cong Q.[_] (++-unit-r xs)

    assoc : (u v w : F₂ X) → (u ⊕F v) ⊕F w ≡ u ⊕F (v ⊕F w)
    assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ xs ys zs →
      cong (_⊕F Q.[ zs ]) (add-on xs ys) ∙ add-on (xs ++ ys) zs
      ∙ cong Q.[_] (++-assoc xs ys zs) ∙ sym (add-on xs (ys ++ zs))
      ∙ cong (Q.[ xs ] ⊕F_) (sym (add-on ys zs))

  private
    slide : (x : X) (xs ys : List X) → Q.[ x ∷ (xs ++ ys) ] ≡ Q.[ xs ++ (x ∷ ys) ]
    slide x [] ys = refl
    slide x (y ∷ xs) ys = Q.eq/ _ _ (swap x y (xs ++ ys))
      ∙ cong (prepend y) (slide x xs ys)

    double-list : (xs : List X) → Q.[ xs ++ xs ] ≡ zeroF
    double-list [] = refl
    double-list (x ∷ xs) = cong (prepend x) (sym (slide x xs xs))
      ∙ Q.eq/ _ _ (twice x (xs ++ xs)) ∙ double-list xs

  opaque
    double : (v : F₂ X) → v ⊕F v ≡ zeroF
    double = Q.elimProp (λ _ → Q.squash/ _ _) λ xs → add-on xs xs ∙ double-list xs

    sum-zero : (v w : F₂ X) → v ⊕F w ≡ zeroF → v ≡ w
    sum-zero v w p = sym (runit v) ∙ cong (v ⊕F_) (sym (double w))
      ∙ sym (assoc v w w) ∙ cong (_⊕F w) p

  module Normalize (dec : Discrete X) where
    Fresh : X → List X → Type
    Fresh x [] = Unit
    Fresh x (y ∷ ys) = (¬ (x ≡ y)) × Fresh x ys

    NoDup : List X → Type
    NoDup [] = Unit
    NoDup (x ∷ xs) = Fresh x xs × NoDup xs

    toggle : X → List X → List X
    toggle x [] = x ∷ []
    toggle x (y ∷ ys) with dec x y
    ... | yes _ = ys
    ... | no _ = y ∷ toggle x ys

    toggle-fresh : (z x : X) (xs : List X)
      → ¬ (z ≡ x) → Fresh z xs → Fresh z (toggle x xs)
    toggle-fresh z x [] zx _ = zx , tt
    toggle-fresh z x (y ∷ ys) zx p with dec x y
    ... | yes _ = p .snd
    ... | no _ = p .fst , toggle-fresh z x ys zx (p .snd)

    toggle-nodup : (x : X) (xs : List X) → NoDup xs → NoDup (toggle x xs)
    toggle-nodup x [] _ = tt , tt
    toggle-nodup x (y ∷ ys) p with dec x y
    ... | yes _ = p .snd
    ... | no xy = toggle-fresh y x ys (λ yx → xy (sym yx)) (p .fst)
      , toggle-nodup x ys (p .snd)

    toggle-equal : (x : X) (xs : List X) → Q.[ toggle x xs ] ≡ Q.[ x ∷ xs ]
    toggle-equal x [] = refl
    toggle-equal x (y ∷ ys) with dec x y
    ... | yes p = sym (Q.eq/ _ _ (twice x ys)) ∙ cong (λ z → Q.[ x ∷ z ∷ ys ]) p
    ... | no _ = cong (prepend y) (toggle-equal x ys) ∙ Q.eq/ _ _ (swap y x ys)

    normal : List X → List X
    normal [] = []
    normal (x ∷ xs) = toggle x (normal xs)

    normal-nodup : (xs : List X) → NoDup (normal xs)
    normal-nodup [] = tt
    normal-nodup (x ∷ xs) = toggle-nodup x (normal xs) (normal-nodup xs)

    normal-equal : (xs : List X) → Q.[ normal xs ] ≡ Q.[ xs ]
    normal-equal [] = refl
    normal-equal (x ∷ xs) = toggle-equal x (normal xs) ∙ cong (prepend x) (normal-equal xs)
