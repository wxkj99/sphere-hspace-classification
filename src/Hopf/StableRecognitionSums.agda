{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionSums where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.List.Base using (List; []; _∷_; map)
import Cubical.HITs.SetQuotients as Q

-- Free F₂ vector space: finite lists modulo commuting summands and
-- deleting equal adjacent pairs, also underneath any prefix.
data Move {X : Type} : List X → List X → Type where
  swap : ∀ x y xs → Move (x ∷ y ∷ xs) (y ∷ x ∷ xs)
  twice : ∀ x xs → Move (x ∷ x ∷ xs) xs
  under : ∀ x {xs ys} → Move xs ys → Move (x ∷ xs) (x ∷ ys)

F₂ : Type → Type
F₂ X = List X Q./ Move

private
  mapMove : ∀ {X Y : Type} (f : X → Y) {xs ys} → Move xs ys → Move (map f xs) (map f ys)
  mapMove f (swap x y xs) = swap (f x) (f y) (map f xs)
  mapMove f (twice x xs) = twice (f x) (map f xs)
  mapMove f (under x z) = under (f x) (mapMove f z)

relabel : ∀ {X Y : Type} (f : X → Y) → F₂ X → F₂ Y
relabel f = Q.rec Q.squash/ (λ xs → Q.[ map f xs ]) (λ _ _ e → Q.eq/ _ _ (mapMove f e))

private
  cancelMap : ∀ {X Y : Type} (f : X → Y) (g : Y → X) → (∀ x → g (f x) ≡ x)
            → (xs : List X) → map g (map f xs) ≡ xs
  cancelMap f g e [] = refl
  cancelMap f g e (x ∷ xs) = cong₂ _∷_ (e x) (cancelMap f g e xs)

relabelIso : ∀ {X Y : Type} → Iso X Y → Iso (F₂ X) (F₂ Y)
relabelIso e .Iso.fun = relabel (Iso.fun e)
relabelIso e .Iso.inv = relabel (Iso.inv e)
relabelIso e .Iso.ret = Q.elimProp (λ _ → Q.squash/ _ _) λ xs → cong Q.[_] (cancelMap _ _ (Iso.ret e) xs)
relabelIso e .Iso.sec = Q.elimProp (λ _ → Q.squash/ _ _) λ xs → cong Q.[_] (cancelMap _ _ (Iso.sec e) xs)

