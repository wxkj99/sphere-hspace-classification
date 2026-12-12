{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFirstStageNormalized where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Data.Unit using (Unit*; tt*)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRawFiberSquares as Raw
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionSmashFiberNaturality as First
import Hopf.StableRecognitionSmashFiberGeneratorNaturality as Generator
import Hopf.StableRecognitionSmashFirstStageGenerator as Starting
import Hopf.StableRecognitionSmashFirstStageWord as Word
import Hopf.StableRecognitionSmashFirstNullNaturality as Null
import Hopf.StableRecognitionSmashFirstStagePathAlgebra as Algebra
import Hopf.StableRecognitionFiberPasting as Pasting

-- The concrete original maps, concrete normalized coordinates, and
-- the exact remaining two composition faces are all displayed here.
-- The value lemmas still require these two faces; this module does
-- not claim to have supplied the generator-composition theorem.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  private
    module S = Source.At A B X Y f g
    module G = Starting.At A B X Y f g
    module N = G.N
    module W = Word.At A B X Y f g
    module Q = Null.At A B X Y f g
    module E = First.FirstComposition S.F.F S.G.F Unit* X Y
      (λ _ → tt*) (λ _ → f (pt A)) (λ y → g (fst y))
    module R = S.RestrictFirst
    module U = Generator.At S.F.F S.G.F Unit* Y
      (λ _ → tt*) (λ y → g (fst y))
    module C = Generator.At E.A∙ S.G.F X Y
      (λ _ → f (pt A)) (λ y → g (fst y))
    module H = Generator.At S.F.F S.G.F (typ A) Y
      fst (λ y → g (fst y))
    module F = Generator.At A S.G.F X Y f (λ y → g (fst y))

  LeftFiber RightFiber Intermediate : Pointed₀
  LeftFiber = S.F.F
  RightFiber = S.G.F
  Intermediate = Square.On.total-fiber R.F.square

  input : A →∙ (X , f (pt A))
  input = S.F.f∙

  bottom : fiber∙ R.F.av →∙ fiber∙ R.F.β
  bottom = Square.On.row-map R.F.square

  pre-source : LeftFiber ⋀∙ RightFiber →∙ Intermediate
  pre-source = R.restrict ∘∙
    (N.O.left-back ∘∙ (N.O.before-extension ∘∙ N.canonical))

  factorization : (z : typ (LeftFiber ⋀∙ RightFiber))
    → fst S.map z ≡ fst S.RestrictSecond.map (fst pre-source z)
  factorization = N.source-value

  end : (y : typ RightFiber) → F.target (f (pt A)) y (snd y) ≡ pt (fiber∙ R.F.β)
  end y = sym (C.value tt* y (snd y)) ∙
    (Pasting.action E.Extend.lower-map (G.tail y) ∙ R.Restrict.correction)

  coordinates : (y : typ RightFiber) → Raw.Data input bottom
  Raw.Data.upper (coordinates y) a = F.source a y (snd y)
  Raw.Data.lower (coordinates y) = (λ x → F.target x y (snd y)) , end y
  Raw.Data.homotopy (coordinates y) a = F.value a y (snd y)

  RestrictFace ExtendFace : typ LeftFiber → typ RightFiber → Type
  RestrictFace x y =
    R.row-composition (H.source x y (snd y))
      ∙ (cong (fst bottom) (H.value x y (snd y))
        ∙ F.value (fst x) y (snd y))
      ≡ Q.Before.value x y (snd y)
  ExtendFace x y =
    E.row-composition (U.source x y (snd y))
      ∙ (cong (fst (Square.On.row-map E.F.square)) (U.value x y (snd y))
        ∙ C.value tt* y (snd y))
      ≡ Q.After.value x y (snd y)

  word-value : (x : typ LeftFiber) (y : typ RightFiber)
    → RestrictFace x y → ExtendFace x y
    → W.word (fst (G.standard x y)) (snd (G.standard x y))
      ≡ cong (fst bottom) (H.value x y (snd y))
        ∙ snd (Raw.map (coordinates y) x)
  word-value x y restrict-face extend-face =
    cong (λ q → sym (R.row-composition (H.source x y (snd y)))
      ∙ ((W.null-value (H.source x y (snd y))
        ∙ (E.row-composition (H.source x y (snd y)) ∙ q))
        ∙ R.Restrict.correction))
      (Pasting.action-prefix E.Extend.lower-map (U.value x y (snd y)) (G.tail y))
    ∙ Algebra.normalize
      (R.row-composition (H.source x y (snd y)))
      (cong (fst bottom) (H.value x y (snd y)))
      (F.value (fst x) y (snd y))
      (Q.Before.value x y (snd y))
      (W.null-value (H.source x y (snd y)))
      (Q.After.value x y (snd y))
      (Q.variation x y)
      (E.row-composition (H.source x y (snd y)))
      (cong (fst (Square.On.row-map E.F.square)) (U.value x y (snd y)))
      (C.value tt* y (snd y))
      (Pasting.action E.Extend.lower-map (G.tail y))
      R.Restrict.correction
      restrict-face (Q.value x y) extend-face

  normalized : (x : typ LeftFiber) (y : typ RightFiber)
    → RestrictFace x y → ExtendFace x y
    → W.before (G.standard x y) ≡ Raw.map (coordinates y) x
  normalized x y restrict-face extend-face = Pasting.fiber-path (fst bottom)
    (H.value x y (snd y)) (word-value x y restrict-face extend-face)

  pre-value : (x : typ LeftFiber) (y : typ RightFiber)
    → RestrictFace x y → ExtendFace x y
    → fst pre-source (inr (x , y)) ≡ Raw.map (coordinates y) x
  pre-value x y restrict-face extend-face =
    cong (λ z → fst R.restrict (fst N.O.left-back (fst N.O.before-extension z)))
      (G.canonical-generator x y)
    ∙ W.before-value (G.standard x y)
    ∙ normalized x y restrict-face extend-face

  value : (x : typ LeftFiber) (y : typ RightFiber)
    → RestrictFace x y → ExtendFace x y
    → fst S.map (inr (x , y))
      ≡ fst S.RestrictSecond.map (Raw.map (coordinates y) x)
  value x y restrict-face extend-face = W.value x y
    ∙ cong (fst S.RestrictSecond.map) (normalized x y restrict-face extend-face)
