{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFiberPointedNormalForm where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.HITs.Pushout.Base using (inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionRawFiberPointedSquare as Complete
import Hopf.StableRecognitionPointedRowBasicNaturality as Natural
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary

-- A whole-fiber generator formula supplies the point cell from the
-- ORIGINAL smash map's collapsed axis.  No separate based-face
-- hypothesis and no selection of pointwise truncated fillers is used.
-- The actual geometric generator formula is supplied at the use site.
module At {A B C D Y : Pointed₀}
  (f : A →∙ B) (h : C →∙ D)
  (K : fiber∙ f ⋀∙ Y →∙ fiber∙ h)
  (coordinates : (y : typ Y) → Raw.Data f h)
  (formula : (x : typ (fiber∙ f)) (y : typ Y)
    → fst K (inr (x , y)) ≡ Raw.map (coordinates y) x) where

  point : (y : typ Y)
    → Raw.map (coordinates y) (pt (fiber∙ f)) ≡ pt (fiber∙ h)
  point y = sym (formula (pt (fiber∙ f)) y)
    ∙ cong (fst K) (sym (push (inr y))) ∙ snd K

  module AtRight (y : typ Y) where
    module Square = Complete.At (coordinates y) (point y)
    module Connect = Natural.At Square.square

  connect-value : (p : typ (Ω B)) (y : typ Y)
    → fst K (inr (fst (Boundary.basic f) p , y))
      ≡ fst (Boundary.basic h) (fst (Ω→ (Raw.Data.lower (coordinates y))) p)
  connect-value p y = formula (fst (Boundary.basic f) p) y
    ∙ AtRight.Connect.natural-value y p
