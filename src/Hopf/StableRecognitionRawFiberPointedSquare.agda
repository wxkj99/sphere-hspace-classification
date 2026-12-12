{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionRawFiberPointedSquare where

-- A COMPLETE basepoint path in the target fiber supplies exactly the
-- missing point two-cell of an ordinary fiber square.  The prescribed
-- lower pointed map and ordinary homotopy are unchanged.  In particular
-- this requires no homogeneity and no separately chosen filler.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Path using (Square→compPath; compPathR→PathP)
open import Cubical.Data.Sigma using (ΣPathP)
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionPointedFiberSquare as Square

module At {A B C D : Pointed₀} {f : A →∙ B} {g : C →∙ D}
  (d : Raw.Data f g) (σ : Raw.map d (pt (fiber∙ f)) ≡ pt (fiber∙ g)) where
  private
    module d = Raw.Data d

  upper : A →∙ C
  upper = d.upper , cong fst σ

  private
    tail : fst d.lower (fst f (pt A)) ≡ pt D
    tail = cong (fst d.lower) (snd f) ∙ snd d.lower

    point-equation : snd (g ∘∙ upper) ≡ d.homotopy (pt A) ∙ tail
    point-equation = Square→compPath (λ i j → snd (σ i) j)
      ∙ sym (rUnit (d.homotopy (pt A) ∙ tail))

    point-face : PathP (λ i → d.homotopy (pt A) i ≡ pt D)
      (snd (g ∘∙ upper)) (snd (d.lower ∘∙ f))
    point-face = compPathR→PathP
      (point-equation ∙ cong (d.homotopy (pt A) ∙_) (rUnit tail))

  face : g ∘∙ upper ≡ d.lower ∘∙ f
  face = ΣPathP (funExt d.homotopy , point-face)

  square : Square.PointedSquare A B C D
  square .Square.PointedSquare.top = f
  square .Square.PointedSquare.bottom = g
  square .Square.PointedSquare.left = upper
  square .Square.PointedSquare.right = d.lower
  square .Square.PointedSquare.commutes = face

  homotopy-value : (a : typ A) → Square.On.homotopy square a ≡ d.homotopy a
  homotopy-value a = refl

  map : fiber∙ f →∙ fiber∙ g
  map = Square.On.row-map square

  value : (z : typ (fiber∙ f)) → fst map z ≡ Raw.map d z
  value z = refl

  data-value : Raw.of-square square ≡ d
  data-value = refl
