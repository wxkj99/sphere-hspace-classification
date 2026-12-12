{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopSwap where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀comm→∙; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionBorelTransposeEvaluation as Evaluate
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second

-- Moving the unlooped input outside the adjunction does not introduce
-- a coordinate permutation.  The sign appears later, when this map is
-- looped in the first input, as proved by SmashLoopSecondProduct.
module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
  (homogeneous : isHomogeneous Z) where
  private
    swapped : Y ⋀∙ X →∙ Z
    swapped = μ ∘∙ ⋀comm→∙
    module P = Mapping.Smash X Y Z μ
    module E = Evaluate.Smash Y X Z swapped

  fixed : (x : typ X) → E.fixed-right x ≡ fst P.curried x
  fixed x = →∙Homogeneous≡ homogeneous refl

  loop-swap : First.At.loop-first Y X Z swapped ∘∙ ⋀comm→∙
    ≡ Second.At.loop-second X Y Z μ
  loop-swap = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x p →
    E.value 1 x p ∙ cong (λ f → fst (Ω→ f) p) (fixed x)
