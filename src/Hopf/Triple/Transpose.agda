{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Triple.Transpose where

open import Basics
open import Cubical.Data.Maybe using (Maybe; just; nothing)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Hopf.Triple.Degrees
open import Hopf.ModTwo using (module Linear)

private
  match : ∀ x y → Maybe (Path Label x y)
  match x y with discreteℕ (part x) (part y)
  ... | no _ = nothing
  match (plain x) (plain y) | yes e = just (cong plain e)
  match (up x) (up y) | yes e = just (cong up e)
  match _ _ | yes _ = nothing

  insert : Label → Cell → List Row → List Row
  insert x p [] = (x , p ∷ []) ∷ []
  insert x p ((y , qs) ∷ ys) with match x y
  ... | just _ = (y , p ∷ qs) ∷ ys
  ... | nothing = (y , qs) ∷ insert x p ys

  gather : Label → List Cell → List Row → List Row
  gather x [] ys = ys
  gather x ((y , z) ∷ qs) ys = insert z (x , y) (gather x qs ys)

-- Rotation (a,b,c) ↦ (c,a,b), collecting equal first indices.
columns : List Row → List Row
columns [] = []
columns ((x , ps) ∷ xs) = gather x ps (columns xs)

module Reorder {X : Type} (n : ℕ) where
  open Linear {X} n using (V; _⊞_; z; runit; assoc; exchange) renaming (listSum to sum)

  Weight = Label → Label → Label → V

  rotate : Weight → Weight
  rotate f t x y = f x y t

  value : Weight → Row → V
  value f (x , ps) = sum (λ p → f x (p .fst) (p .snd)) ps

  private
    place : ∀ f x p ys → sum (value f) (insert x p ys) ≡ f x (p .fst) (p .snd) ⊞ sum (value f) ys
    place f x p [] = cong (_⊞ z) (runit _)
    place f x p ((y , qs) ∷ ys) with match x y
    ... | just iden = sym (assoc _ _ _) ∙ cong (λ w → f w (p .fst) (p .snd) ⊞
      sum (value f) ((y , qs) ∷ ys)) (sym iden)
    ... | nothing = cong (value f (y , qs) ⊞_) (place f x p ys) ∙ exchange _ _ _

    collect : ∀ f x ps ys → sum (value (rotate f)) (gather x ps ys)
      ≡ value f (x , ps) ⊞ sum (value (rotate f)) ys
    collect f x [] ys = sym (Linear.unit {X} n _)
    collect f x ((y , t) ∷ ps) ys = place (rotate f) t (x , y) (gather x ps ys)
      ∙ cong (f x y t ⊞_) (collect f x ps ys) ∙ assoc _ _ _

  transpose : ∀ f xs → sum (value f) xs ≡ sum (value (rotate f)) (columns xs)
  transpose f [] = refl
  transpose f ((x , ps) ∷ xs) =
    cong (value f (x , ps) ⊞_) (transpose f xs) ∙ sym (collect f x ps (columns xs))
