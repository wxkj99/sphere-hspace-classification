{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFiberSecond where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionBasedSquareCompletion as Based
import Hopf.StableRecognitionBasedSquareNormalization as Normalize
import Hopf.StableRecognitionSmashFiberSource as Source

-- Both modules below retain the actual strict-smash common face.
-- Their final pointed maps use an explicitly solved lower point path;
-- comparison with an independently prescribed lower point is a further
-- normalization theorem, not a consequence asserted here.
module Codomain (A B : Pointed₀) (X Y Z : Type)
  (f : typ A → X) (g : typ B → Y) (k : Y → Z) where
  module S = Source.StrictSquare A B X Y f g
  module T = Source.StrictSquare A B X Z f (λ b → k (g b))
  module K = Source.StrictSquare A S.Y∙ X Z f k

  top-composition : (z : typ S.U) → fst T.av z ≡ fst K.av (fst S.av z)
  top-composition (inl _) = refl
  top-composition (inr _) = refl
  top-composition (push (inl _) _) = refl
  top-composition (push (inr _) _) = refl
  top-composition (push (push _ _) _) = refl

  bottom-composition : (z : typ S.W) → fst T.β z ≡ fst K.β (fst S.β z)
  bottom-composition (inl _) = refl
  bottom-composition (inr _) = refl
  bottom-composition (push (inl _) _) = refl
  bottom-composition (push (inr _) _) = refl
  bottom-composition (push (push _ _) _) = refl

  top-square : Square.PointedSquare S.U S.V T.U T.V
  Square.PointedSquare.top top-square = S.av
  Square.PointedSquare.bottom top-square = T.av
  Square.PointedSquare.left top-square = idfun∙ S.U
  Square.PointedSquare.right top-square = K.av
  Square.PointedSquare.commutes top-square = ΣPathP (funExt top-composition , refl)

  bottom-square : Square.PointedSquare S.W S.T T.W T.T
  Square.PointedSquare.top bottom-square = S.β
  Square.PointedSquare.bottom bottom-square = T.β
  Square.PointedSquare.left bottom-square = idfun∙ S.W
  Square.PointedSquare.right bottom-square = K.β
  Square.PointedSquare.commutes bottom-square = ΣPathP (funExt bottom-composition , refl)

  face : T.α ∘∙ K.av ≡ K.β ∘∙ S.α
  face = sym (Square.PointedSquare.commutes K.square)

  cube : (z : typ S.U)
    → PathP (λ t → fst T.β (fst S.bh z) ≡ fst (face t) (fst S.av z))
      (T.interchange z ∙ cong (fst T.α) (top-composition z))
      (bottom-composition (fst S.bh z) ∙ cong (fst K.β) (S.interchange z))
  cube (inl _) = refl
  cube (inr _) = refl
  cube (push (inl _) _) = refl
  cube (push (inr _) _) = refl
  cube (push (push _ _) _) = refl

  data-path : Raw.compose (Raw.of-square top-square) (Raw.of-square T.square)
    ≡ Raw.compose (Raw.of-square S.square) (Raw.of-square bottom-square)
  Raw.Data.upper (data-path _) = fst S.bh
  Raw.Data.lower (data-path t) = face t
  Raw.Data.homotopy (data-path t) z = cube z t

  row-homotopy : (z : typ (fiber∙ S.av))
    → fst (Square.On.row-map T.square) (fst (Square.On.row-map top-square) z)
      ≡ fst (Square.On.row-map bottom-square) (fst (Square.On.row-map S.square) z)
  row-homotopy z = sym (Raw.composition
      (Raw.of-square top-square) (Raw.of-square T.square) z)
    ∙ cong (λ d → Raw.map d z) data-path
    ∙ Raw.composition (Raw.of-square S.square) (Raw.of-square bottom-square) z

  module Complete = Based.Complete (Square.On.row-map S.square)
    (Square.On.row-map T.square) (Square.On.row-map top-square)
    (fst (Square.On.row-map bottom-square)) row-homotopy

  module Choices = Normalize.Complete (Square.On.row-map S.square)
    (Square.On.row-map T.square) (Square.On.row-map top-square)
    (fst (Square.On.row-map bottom-square)) row-homotopy

  abstract
    map : Square.On.total-fiber S.square →∙ Square.On.total-fiber T.square
    map = Complete.map

    map-vertex : (z : typ (Square.On.total-fiber S.square))
      → fst (fst (fst map z)) ≡ fst (fst z)
    map-vertex z = refl

    map-top : (z : typ (Square.On.total-fiber S.square))
      → fst (fst map z) ≡ fst (Square.On.row-map top-square) (fst z)
    map-top z = refl

    map-normalization : (x : Choices.Choice)
      → map ≡ Square.On.row-map (Choices.square x)
    map-normalization = Choices.map-normalization

module Domain (A B₀ : Pointed₀) (B X Y : Type)
  (f : typ A → X) (h : typ B₀ → B) (g : B → Y) where
  B∙ : Pointed₀
  B∙ = B , h (pt B₀)
  module S = Source.StrictSquare A B₀ X Y f (λ b → g (h b))
  module T = Source.StrictSquare A B∙ X Y f g
  module K = Source.StrictSquare A B₀ X B f h

  top-composition : (z : typ S.U) → fst S.av z ≡ fst T.av (fst K.av z)
  top-composition (inl _) = refl
  top-composition (inr _) = refl
  top-composition (push (inl _) _) = refl
  top-composition (push (inr _) _) = refl
  top-composition (push (push _ _) _) = refl

  bottom-composition : (z : typ S.W) → fst S.β z ≡ fst T.β (fst K.β z)
  bottom-composition (inl _) = refl
  bottom-composition (inr _) = refl
  bottom-composition (push (inl _) _) = refl
  bottom-composition (push (inr _) _) = refl
  bottom-composition (push (push _ _) _) = refl

  top-square : Square.PointedSquare S.U S.V T.U T.V
  Square.PointedSquare.top top-square = S.av
  Square.PointedSquare.bottom top-square = T.av
  Square.PointedSquare.left top-square = K.av
  Square.PointedSquare.right top-square = idfun∙ S.V
  Square.PointedSquare.commutes top-square =
    ΣPathP (funExt (λ z → sym (top-composition z)) , refl)

  bottom-square : Square.PointedSquare S.W S.T T.W T.T
  Square.PointedSquare.top bottom-square = S.β
  Square.PointedSquare.bottom bottom-square = T.β
  Square.PointedSquare.left bottom-square = K.β
  Square.PointedSquare.right bottom-square = idfun∙ S.T
  Square.PointedSquare.commutes bottom-square =
    ΣPathP (funExt (λ z → sym (bottom-composition z)) , refl)

  cube : (z : typ S.U)
    → PathP (λ t → fst T.β (sym (K.interchange z) t) ≡ fst S.α (fst S.av z))
      (T.interchange (fst K.av z) ∙ cong (fst T.α) (sym (top-composition z)))
      (sym (bottom-composition (fst S.bh z)) ∙ S.interchange z)
  cube (inl _) = refl
  cube (inr _) = refl
  cube (push (inl _) _) = refl
  cube (push (inr _) _) = refl
  cube (push (push _ _) _) = refl

  data-path : Raw.compose (Raw.of-square top-square) (Raw.of-square T.square)
    ≡ Raw.compose (Raw.of-square S.square) (Raw.of-square bottom-square)
  Raw.Data.upper (data-path t) z = sym (K.interchange z) t
  Raw.Data.lower (data-path _) = T.α ∘∙ idfun∙ S.V
  Raw.Data.homotopy (data-path t) z = cube z t

  row-homotopy : (z : typ (fiber∙ S.av))
    → fst (Square.On.row-map T.square) (fst (Square.On.row-map top-square) z)
      ≡ fst (Square.On.row-map bottom-square) (fst (Square.On.row-map S.square) z)
  row-homotopy z = sym (Raw.composition
      (Raw.of-square top-square) (Raw.of-square T.square) z)
    ∙ cong (λ d → Raw.map d z) data-path
    ∙ Raw.composition (Raw.of-square S.square) (Raw.of-square bottom-square) z

  module Complete = Based.Complete (Square.On.row-map S.square)
    (Square.On.row-map T.square) (Square.On.row-map top-square)
    (fst (Square.On.row-map bottom-square)) row-homotopy

  module Choices = Normalize.Complete (Square.On.row-map S.square)
    (Square.On.row-map T.square) (Square.On.row-map top-square)
    (fst (Square.On.row-map bottom-square)) row-homotopy

  abstract
    map : Square.On.total-fiber S.square →∙ Square.On.total-fiber T.square
    map = Complete.map

    map-vertex : (z : typ (Square.On.total-fiber S.square))
      → fst (fst (fst map z)) ≡ fst K.av (fst (fst z))
    map-vertex z = refl

    map-top : (z : typ (Square.On.total-fiber S.square))
      → fst (fst map z) ≡ fst (Square.On.row-map top-square) (fst z)
    map-top z = refl

    map-normalization : (x : Choices.Choice)
      → map ≡ Square.On.row-map (Choices.square x)
    map-normalization = Choices.map-normalization
