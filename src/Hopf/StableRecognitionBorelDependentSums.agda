{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelDependentSums where

-- Finite sums with a proof carried by each entry.  These are ordinary
-- module sums; the proofs only select the exact bidegree coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isProp×)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBorelSubbasis using (All)

all-prop : {X : Type} {P : X → Type} → ((x : X) → isProp (P x))
  → (xs : List X) → isProp (All P xs)
all-prop prop [] = isPropUnit
all-prop prop (x ∷ xs) = isProp× (prop x) (all-prop prop xs)

all-append : {X : Type} {P : X → Type} (xs ys : List X)
  → All P xs → All P ys → All P (xs ++ ys)
all-append [] ys left right = right
all-append (x ∷ xs) ys left right = fst left , all-append xs ys (snd left) right

all-map : {X Y : Type} {P : X → Type} {Q : Y → Type}
  (f : X → Y) → ((x : X) → P x → Q (f x))
  → (xs : List X) → All P xs → All Q (map f xs)
all-map f witness [] given = tt
all-map f witness (x ∷ xs) given = witness x (fst given) , all-map f witness xs (snd given)

module Over (R : Ring ℓ-zero) where
  module At (X : Type) (P : X → Type) (A : LeftModule R ℓ-zero)
    (value : (x : X) → P x → fst A) where
    private
      module A = LeftModuleStr (snd A)

    sum : (xs : List X) → All P xs → fst A
    sum [] given = A.0m
    sum (x ∷ xs) given = A._+_ (value x (fst given)) (sum xs (snd given))

    append : (xs ys : List X) (left : All P xs) (right : All P ys)
      → sum (xs ++ ys) (all-append xs ys left right)
        ≡ A._+_ (sum xs left) (sum ys right)
    append [] ys left right = sym (A.+IdL (sum ys right))
    append (x ∷ xs) ys left right = cong (A._+_ (value x (fst left)))
        (append xs ys (snd left) right)
      ∙ A.+Assoc (value x (fst left)) (sum xs (snd left)) (sum ys right)

    proof-independent : ((x : X) → isProp (P x))
      → (xs : List X) (left right : All P xs) → sum xs left ≡ sum xs right
    proof-independent prop xs left right = cong (sum xs) (all-prop prop xs left right)

  module Map (X Y : Type) (P : X → Type) (Q : Y → Type)
    (A : LeftModule R ℓ-zero) (f : X → Y)
    (witness : (x : X) → P x → Q (f x))
    (x-value : (x : X) → P x → fst A)
    (y-value : (y : Y) → Q y → fst A)
    (on-entry : (x : X) (px : P x) → y-value (f x) (witness x px) ≡ x-value x px) where
    private
      module X = At X P A x-value
      module Y = At Y Q A y-value
      module A = LeftModuleStr (snd A)

    value : (xs : List X) (given : All P xs)
      → Y.sum (map f xs) (all-map f witness xs given) ≡ X.sum xs given
    value [] given = refl
    value (x ∷ xs) given = cong₂ A._+_ (on-entry x (fst given)) (value xs (snd given))

  module Hom (X : Type) (P : X → Type) (A B : LeftModule R ℓ-zero)
    (f : LeftModuleHom A B) (x-value : (x : X) → P x → fst A)
    (y-value : (x : X) → P x → fst B)
    (on-entry : (x : X) (px : P x) → fst f (x-value x px) ≡ y-value x px) where
    private
      module X = At X P A x-value
      module Y = At X P B y-value
      module B = LeftModuleStr (snd B)

    value : (xs : List X) (given : All P xs)
      → fst f (X.sum xs given) ≡ Y.sum xs given
    value [] given = IsLeftModuleHom.pres0 (snd f)
    value (x ∷ xs) given = IsLeftModuleHom.pres+ (snd f)
        (x-value x (fst given)) (X.sum xs (snd given))
      ∙ cong₂ B._+_ (on-entry x (fst given)) (value xs (snd given))
