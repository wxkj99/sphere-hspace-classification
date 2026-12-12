{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelEmpty where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Unit using (Unit*; tt*; isPropUnit*)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear using (zeroF)

collapse : {A : Type} → (A → Empty.⊥) → (v : F₂ A) → v ≡ zeroF
collapse {A} impossible = Q.elimProp (λ _ → Q.squash/ _ _) on-list
  where
  on-list : (xs : List A) → Path (F₂ A) Q.[ xs ] zeroF
  on-list [] = refl
  on-list (x ∷ xs) = Empty.rec (impossible x)

empty-iso : {A : Type} → (A → Empty.⊥) → Iso (F₂ A) (Unit* {ℓ-zero})
Iso.fun (empty-iso impossible) _ = tt*
Iso.inv (empty-iso impossible) _ = zeroF
Iso.sec (empty-iso impossible) _ = refl
Iso.ret (empty-iso impossible) v = sym (collapse impossible v)
