{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFiberGeneratorNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inr; inl; push)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Smash

-- A full top-fiber value, not just its vertex.  The formula is uniform
-- in f, so applying it to an entire path f_i retains the resulting
-- specified two-dimensional homotopy.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Smash.StrictSquare A B X Y f g

  source : (a : typ A) (b : typ B) → g b ≡ g (pt B)
    → typ (fiber∙ S.av)
  source a b q = inr (a , b) ,
    cong (λ y → inr (a , y)) q ∙ sym (push (inl a))

  target : (x : X) (b : typ B) → g b ≡ g (pt B)
    → typ (fiber∙ S.β)
  target x b q = inr (x , b) ,
    cong (λ y → inr (x , y)) q ∙ sym (push (inl x))

  value : (a : typ A) (b : typ B) (q : g b ≡ g (pt B))
    → fst (Square.On.row-map S.square) (source a b q)
      ≡ target (f a) b q
  value a b q = ΣPathP (refl ,
    sym (lUnit _) ∙ sym (rUnit _)
    ∙ cong-∙ (fst S.α) (cong (λ y → inr (a , y)) q)
        (sym (push (inl a))))
