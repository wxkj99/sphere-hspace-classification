{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPathFunctorCoherence where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isContr→isOfHLevel)
import Hopf.StableRecognitionPathFunctorComposition as Original
import Hopf.StableRecognitionKanPathOperations as Kan
import Hopf.StableRecognitionKanPathFunctor as Functor
import Hopf.StableRecognitionSplitSigmaComposition as Split

-- Work in genuine fibrant singleton types.  Their local split Kan
-- operations project STRICTLY to the original operations in X/Y/Z.
-- Only the local operations are varied; the statement below concerns
-- exactly Original.left and Original.normal, with their original
-- Raw.five and cong/unit fillers.
at-refl : {X Y Z : Type} (f : X → Y) (g : Y → Z) (x : X)
  → Original.left f g (refl {x = x}) refl
    ≡ Original.normal (λ x → g (f x)) refl refl
at-refl {X} {Y} {Z} f g x = cong project
  (isContr→isOfHLevel 3 (isContrSingl (g (f x))) _ _ _ _
    (K.left (refl {x = x , refl}) refl)
    (K.right (refl {x = x , refl}) refl))
  where
  Xₛ Yₛ Zₛ : Type
  Xₛ = Σ[ y ∈ X ] x ≡ y
  Yₛ = Σ[ y ∈ Y ] f x ≡ y
  Zₛ = Σ[ z ∈ Z ] g (f x) ≡ z

  module SX = Split.At X (λ y → x ≡ y)
  module SY = Split.At Y (λ y → f x ≡ y)
  module SZ = Split.At Z (λ z → g (f x) ≡ z)
  module OX = Kan.At Xₛ SX.split-hcomp
  module OZ = Kan.At Zₛ SZ.split-hcomp

  lifted-f : Xₛ → Yₛ
  lifted-f z = f (fst z) , cong f (snd z)

  lifted-g : Yₛ → Zₛ
  lifted-g z = g (fst z) , cong g (snd z)

  module K = Functor.At Xₛ Yₛ Zₛ SX.split-hcomp SY.split-hcomp SZ.split-hcomp lifted-f lifted-g
  module A = Functor.Action Xₛ Zₛ SX.split-hcomp SZ.split-hcomp (λ z → lifted-g (lifted-f z))

  lifted-start : (g (f x) , refl) ≡ (g (f x) , refl)
  lifted-start = A.action (OX.comp (refl {x = x , refl}) refl)

  lifted-end : (g (f x) , refl) ≡ (g (f x) , refl)
  lifted-end = OZ.comp (cong (λ z → lifted-g (lifted-f z)) (refl {x = x , refl}))
    (cong (λ z → lifted-g (lifted-f z)) refl)

  project : lifted-start ≡ lifted-end
    → Original.action (λ x → g (f x)) ((refl {x = x}) ∙ refl)
      ≡ cong (λ x → g (f x)) refl ∙ cong (λ x → g (f x)) refl
  project r i j = fst (r i j)

opaque
  coherent : {X Y Z : Type} (f : X → Y) (g : Y → Z)
    {x y z : X} (p : x ≡ y) (q : y ≡ z)
    → Original.left f g p q ≡ Original.normal (λ x → g (f x)) p q
  coherent f g {x} {y} {z} p q =
    J (λ y p → (z : _) (q : y ≡ z)
        → Original.left f g p q ≡ Original.normal (λ x → g (f x)) p q)
      (λ z q → J (λ z q → Original.left f g refl q ≡ Original.normal (λ x → g (f x)) refl q)
        (at-refl f g x) q) p z q
