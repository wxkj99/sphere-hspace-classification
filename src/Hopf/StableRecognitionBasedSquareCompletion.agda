{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionBasedSquareCompletion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Path using (compPathl-cancel)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionPointedFiberSquare as Square

-- Only the function of the lower side is prescribed here.  Its
-- basepoint path is explicitly solved for; this is not a theorem that
-- an arbitrarily prescribed pointed boundary of a cube has a filler.
module Complete {A B C D : Pointed₀}
  (f : A →∙ B) (g : C →∙ D) (upper : A →∙ C)
  (lower-function : typ B → typ D)
  (homotopy : (a : typ A)
    → fst g (fst upper a) ≡ lower-function (fst f a)) where

  function-path : (λ a → fst g (fst upper a))
    ≡ (λ a → lower-function (fst f a))
  function-path = funExt homotopy

  transported-point : lower-function (fst f (pt A)) ≡ pt D
  transported-point = subst (λ h → h (pt A) ≡ pt D)
    function-path (snd (g ∘∙ upper))

  correction : lower-function (pt B) ≡ pt D
  correction = sym (cong lower-function (snd f)) ∙ transported-point

  correction-equation : cong lower-function (snd f) ∙ correction ≡ transported-point
  correction-equation = compPathl-cancel
    (cong lower-function (snd f)) transported-point

  lower-map : B →∙ D
  lower-map = lower-function , correction

  commutes : g ∘∙ upper ≡ lower-map ∘∙ f
  commutes = ΣPathP (function-path , toPathP (sym correction-equation))

  square : Square.PointedSquare A B C D
  Square.PointedSquare.top square = f
  Square.PointedSquare.bottom square = g
  Square.PointedSquare.left square = upper
  Square.PointedSquare.right square = lower-map
  Square.PointedSquare.commutes square = commutes

  -- The correction changes no function, and the resulting total-fiber
  -- map has the exact projection prescribed by upper.
  map : fiber∙ f →∙ fiber∙ g
  map = Square.On.row-map square

  projection : (z : typ (fiber∙ f))
    → fst (fst map z) ≡ fst upper (fst z)
  projection _ = refl
