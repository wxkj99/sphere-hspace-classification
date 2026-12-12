{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSectionLoopFiberNaturality where

-- The whole row fiber and the library's actual inverse Omega/fiber
-- coordinate commute with section transposition.  Values below retain
-- both coordinates of every fiber, not only its inclusion projection.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionSectionLoopSquare as Assembly
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowBasicNaturality as Row
import Hopf.StableRecognitionLoopLESCoordinates as Loop

module At (B : Type) (A C A' C' : B → Pointed₀)
  (f : (b : B) → A b →∙ C b) (g : (b : B) → A' b →∙ C' b)
  (upper : (b : B) → A b →∙ Ω (A' b))
  (lower : (b : B) → C b →∙ Ω (C' b))
  (face : (b : B) → Ω→ (g b) ∘∙ upper b ≡ lower b ∘∙ f b) where
  private
    module Q = Assembly.At B A C A' C' f g upper lower face

  row : fiber∙ Q.source →∙ fiber∙ (Ω→ Q.target)
  row = Square.On.row-map (Row.square Q.source (Ω→ Q.target) Q.up Q.down Q.assembled)

  pointwise-row : (b : B) → fiber∙ (f b) →∙ fiber∙ (Ω→ (g b))
  pointwise-row b = Square.On.row-map
    (Row.square (f b) (Ω→ (g b)) (upper b) (lower b) (face b))

  raised : fiber∙ Q.source →∙ Ω (fiber∙ Q.target)
  raised = Loop.At.fiber-map Q.target ∘∙ row

  pointwise-raised : (b : B) → fiber∙ (f b) →∙ Ω (fiber∙ (g b))
  pointwise-raised b = Loop.At.fiber-map (g b) ∘∙ pointwise-row b

  source-component : typ (fiber∙ Q.source) → (b : B) → typ (fiber∙ (f b))
  source-component (x , p) b = x b , λ i → p i b

  loop-component : typ (Ω (fiber∙ Q.target)) → (b : B) → typ (Ω (fiber∙ (g b)))
  loop-component p b i = fst (p i) b , λ j → snd (p i) j b

  value : (z : typ (fiber∙ Q.source)) (b : B)
    → loop-component (fst raised z) b
      ≡ fst (pointwise-raised b) (source-component z b)
  value z b = refl
