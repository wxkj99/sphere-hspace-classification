{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFiberNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙→refl_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionBasedSquareCompletion as Based
import Hopf.StableRecognitionBasedSquareNormalization as Normalize
import Hopf.StableRecognitionSmashFiberSource as Source

-- Composition in the first smash variable.  The path of Data below
-- includes the interchange face and the basepoint path of the lower
-- arrow.  Mapping it into actual fibers gives the raw row formula.
module FirstComposition (A₀ B : Pointed₀) (A X Y : Type)
  (h : typ A₀ → A) (f : A → X) (g : typ B → Y) where
  A∙ : Pointed₀
  A∙ = A , h (pt A₀)

  module H = Source.StrictSquare A₀ B A Y h g
  module F = Source.StrictSquare A∙ B X Y f g
  module C = Source.StrictSquare A₀ B X Y (λ a → f (h a)) g

  composite-left : (z : typ H.U)
    → fst C.bh z ≡ fst F.bh (fst H.bh z)
  composite-left (inl _) = refl
  composite-left (inr _) = refl
  composite-left (push (inl _) _) = refl
  composite-left (push (inr _) _) = refl
  composite-left (push (push _ _) _) = refl

  composite-right : (z : typ H.V)
    → fst C.α z ≡ fst F.α (fst H.α z)
  composite-right (inl _) = refl
  composite-right (inr _) = refl
  composite-right (push (inl _) _) = refl
  composite-right (push (inr _) _) = refl
  composite-right (push (push _ _) _) = refl

  interchange-composition : (z : typ H.U)
    → PathP (λ t → fst C.β (composite-left z t)
        ≡ composite-right (fst H.av z) t)
      (C.interchange z)
      (F.interchange (fst H.bh z) ∙ cong (fst F.α) (H.interchange z))
  interchange-composition (inl _) = rUnit refl
  interchange-composition (inr _) = rUnit refl
  interchange-composition (push (inl _) _) = rUnit refl
  interchange-composition (push (inr _) _) = rUnit refl
  interchange-composition (push (push _ _) _) = rUnit refl

  data-path : Raw.of-square C.square
    ≡ Raw.compose (Raw.of-square H.square) (Raw.of-square F.square)
  Raw.Data.upper (data-path t) z = composite-left z t
  Raw.Data.lower (data-path t) = (λ z → composite-right z t) , rUnit refl t
  Raw.Data.homotopy (data-path t) z = interchange-composition z t

  row-composition : (z : typ (fiber∙ C.av))
    → fst (Square.On.row-map C.square) z
      ≡ fst (Square.On.row-map F.square) (fst (Square.On.row-map H.square) z)
  row-composition z = cong (λ d → Raw.map d z) data-path
    ∙ Raw.composition (Raw.of-square H.square) (Raw.of-square F.square) z

  -- Codomain extension in the first variable.  Its lower point is
  -- the explicit correction determined by the displayed row formula.
  module Extend = Based.Complete (Square.On.row-map H.square)
    (Square.On.row-map C.square) (idfun∙ (fiber∙ H.av))
    (fst (Square.On.row-map F.square)) row-composition

  module ExtendChoices = Normalize.Complete (Square.On.row-map H.square)
    (Square.On.row-map C.square) (idfun∙ (fiber∙ H.av))
    (fst (Square.On.row-map F.square)) row-composition

  abstract
    extend : Square.On.total-fiber H.square →∙ Square.On.total-fiber C.square
    extend = Extend.map

    extend-vertex : (z : typ (Square.On.total-fiber H.square))
      → fst (fst (fst extend z)) ≡ fst (fst z)
    extend-vertex z = refl

    extend-top : (z : typ (Square.On.total-fiber H.square))
      → fst (fst extend z) ≡ fst z
    extend-top z = refl

    extend-normalization : (x : ExtendChoices.Choice)
      → extend ≡ Square.On.row-map (ExtendChoices.square x)
    extend-normalization = ExtendChoices.map-normalization

  -- Domain restriction in the first variable uses the same formula
  -- in the reverse direction; its lower function is literally id.
  module Restrict = Based.Complete (Square.On.row-map C.square)
    (Square.On.row-map F.square) (Square.On.row-map H.square)
    (idfun (typ (fiber∙ F.β))) (λ z → sym (row-composition z))

  module RestrictChoices = Normalize.Complete (Square.On.row-map C.square)
    (Square.On.row-map F.square) (Square.On.row-map H.square)
    (idfun (typ (fiber∙ F.β))) (λ z → sym (row-composition z))

  abstract
    restrict : Square.On.total-fiber C.square →∙ Square.On.total-fiber F.square
    restrict = Restrict.map

    restrict-vertex : (z : typ (Square.On.total-fiber C.square))
      → fst (fst (fst restrict z)) ≡ fst H.bh (fst (fst z))
    restrict-vertex z = refl

    restrict-top : (z : typ (Square.On.total-fiber C.square))
      → fst (fst restrict z) ≡ fst (Square.On.row-map H.square) (fst z)
    restrict-top z = refl

    restrict-normalization : (x : RestrictChoices.Choice)
      → restrict ≡ Square.On.row-map (RestrictChoices.square x)
    restrict-normalization = RestrictChoices.map-normalization
