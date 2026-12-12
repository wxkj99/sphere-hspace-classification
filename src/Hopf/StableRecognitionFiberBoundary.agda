{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiberBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionFiberPasting as Pasting

constant : (A D : Pointed₀) → A →∙ D
constant A D = (λ _ → pt D) , refl

-- A pointed nullhomotopy supplies the entire map on the actual fiber.
-- This does not ask for a selected representative of a truncated class.
module FromNull {A B D : Pointed₀} (f : A →∙ B) (lower : B →∙ D)
  (q : lower ∘∙ f ≡ constant A D) where

  U : Pointed₀
  U = Unit* , tt*

  upper : A →∙ U
  upper = (λ _ → tt*) , refl

  bottom : U →∙ D
  bottom = (λ _ → pt D) , refl

  face : bottom ∘∙ upper ≡ lower ∘∙ f
  face = ΣPathP (refl , sym (rUnit refl)) ∙ sym q

  square : Square.PointedSquare A B U D
  Square.PointedSquare.top square = f
  Square.PointedSquare.bottom square = bottom
  Square.PointedSquare.left square = upper
  Square.PointedSquare.right square = lower
  Square.PointedSquare.commutes square = face

  collapse : fiber∙ bottom →∙ Ω D
  collapse = snd , refl

  boundary : fiber∙ f →∙ Ω D
  boundary = collapse ∘∙ Square.On.row-map square

  value : (a : typ A) (p : fst f a ≡ pt B)
    → fst boundary (a , p)
      ≡ sym (λ i → fst (q i) a) ∙ Pasting.action lower p
  value a p = cong (_∙ Pasting.action lower p)
    (cong-∙ (λ h → fst h a)
      (ΣPathP (refl , sym (rUnit refl))) (sym q)
     ∙ sym (lUnit (λ i → fst (q (~ i)) a)))

module ChangeLow {A B D : Pointed₀} (f : A →∙ B) where

  move-null : {lower lower' : B →∙ D} → lower ≡ lower'
    → lower ∘∙ f ≡ constant A D → lower' ∘∙ f ≡ constant A D
  move-null h q = sym (cong (_∘∙ f) h) ∙ q

  -- The path may change the lower map's basepoint path.  Both the
  -- nullhomotopy and its boundary are transported together, so no
  -- equality of unpointed functions is substituted for a pointed one.
  comparison : (lower : B →∙ D) {lower' : B →∙ D}
    (h : lower ≡ lower') (q : lower ∘∙ f ≡ constant A D)
    → FromNull.boundary f lower q
      ≡ FromNull.boundary f lower' (move-null h q)
  comparison lower = J
    (λ lower' h → (q : lower ∘∙ f ≡ constant A D)
      → FromNull.boundary f lower q
        ≡ FromNull.boundary f lower' (move-null h q))
    (λ q → cong (FromNull.boundary f lower) (lUnit q))
