{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionStrictSmashLoopEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
import Hopf.StableRecognitionBorelTransposeEvaluation as Evaluation
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second

-- Raw evaluation of a loop differs from Ω→ of a strictly pointed map
-- by the specified unit filler.  Keeping it here avoids erasing the
-- endpoint conjugations of maps that are only pointed, not strict.
strict-loop : (X : Pointed₀) (A : Type) (f : typ X → A)
  (p : typ (Ω X))
  → cong f p ≡ fst (Ω→ {B = A , f (pt X)} (f , refl)) p
strict-loop X A f p i j = doubleCompPath-filler refl (cong f p) refl i j

module At (X Y Z : Pointed₀) (A B C : Type)
  (ex : typ X → A) (ey : typ Y → B) (ez : typ Z → C)
  (μ : X ⋀∙ Y →∙ Z)
  (ν : (A , ex (pt X)) ⋀∙ (B , ey (pt Y)) →∙ (C , ez (pt Z)))
  (homogeneous : isHomogeneous (C , ez (pt Z)))
  (value : (x : typ X) (y : typ Y)
    → ez (fst μ (inr (x , y))) ≡ fst ν (inr (ex x , ey y))) where

  private
    A∙ B∙ C∙ : Pointed₀
    A∙ = A , ex (pt X)
    B∙ = B , ey (pt Y)
    C∙ = C , ez (pt Z)
    ex∙ : X →∙ A∙
    ex∙ = ex , refl
    ey∙ : Y →∙ B∙
    ey∙ = ey , refl
    ez∙ : Z →∙ C∙
    ez∙ = ez , refl
    module P = Evaluation.Smash X Y Z μ
    module Q = Evaluation.Smash A∙ B∙ C∙ ν
    module PM = Mapping.Smash X Y Z μ
    module QM = Mapping.Smash A∙ B∙ C∙ ν

    first-fixed : (y : typ Y)
      → ez∙ ∘∙ P.fixed-right y ≡ Q.fixed-right (ey y) ∘∙ ex∙
    first-fixed y = →∙Homogeneous≡ homogeneous (funExt λ x → value x y)

    second-fixed : (x : typ X)
      → ez∙ ∘∙ fst PM.curried x ≡ fst QM.curried (ex x) ∘∙ ey∙
    second-fixed x = →∙Homogeneous≡ homogeneous (funExt λ y → value x y)

  opaque
    first : (p : typ (Ω X)) (y : typ Y)
      → cong ez (fst (First.At.loop-first X Y Z μ) (inr (p , y)))
        ≡ fst (First.At.loop-first A∙ B∙ C∙ ν) (inr (cong ex p , ey y))
    first p y =
      strict-loop Z C ez (fst (First.At.loop-first X Y Z μ) (inr (p , y)))
      ∙ cong (fst (Ω→ ez∙)) (P.value 1 y p)
      ∙ sym (cong (λ h → fst h p) (Ω→∘∙ ez∙ (P.fixed-right y)))
      ∙ cong (λ h → fst (Ω→ h) p) (first-fixed y)
      ∙ cong (λ h → fst h p) (Ω→∘∙ (Q.fixed-right (ey y)) ex∙)
      ∙ cong (fst (Ω→ (Q.fixed-right (ey y)))) (sym (strict-loop X A ex p))
      ∙ sym (Q.value 1 (ey y) (cong ex p))

    second : (x : typ X) (p : typ (Ω Y))
      → cong ez (fst (Second.At.loop-second X Y Z μ) (inr (x , p)))
        ≡ fst (Second.At.loop-second A∙ B∙ C∙ ν) (inr (ex x , cong ey p))
    second x p =
      strict-loop Z C ez (fst (Second.At.loop-second X Y Z μ) (inr (x , p)))
      ∙ sym (cong (λ h → fst h p) (Ω→∘∙ ez∙ (fst PM.curried x)))
      ∙ cong (λ h → fst (Ω→ h) p) (second-fixed x)
      ∙ cong (λ h → fst h p) (Ω→∘∙ (fst QM.curried (ex x)) ey∙)
      ∙ cong (fst (Ω→ (fst QM.curried (ex x)))) (sym (strict-loop Y B ey p))
