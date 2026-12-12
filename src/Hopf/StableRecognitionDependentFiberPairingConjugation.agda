{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberPairingConjugation where

-- Conjugating a family of full pointed fibre pairings and then
-- assembling gives the same map as conjugating the assembled map.
-- The loop comparison explicitly keeps both target point paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionDependentFiberPairingNaturality as Natural

module At (B : Type)
  (X₁ X₀ Y₁ Y₀ Z₁ Z₀ X₁' X₀' Y₁' Y₀' Z₁' Z₀' : B → Pointed₀)
  (i : (b : B) → X₁ b →∙ X₀ b) (j : (b : B) → Y₁ b →∙ Y₀ b)
  (s : (b : B) → Z₁ b →∙ Z₀ b)
  (i' : (b : B) → X₁' b →∙ X₀' b) (j' : (b : B) → Y₁' b →∙ Y₀' b)
  (s' : (b : B) → Z₁' b →∙ Z₀' b)
  (left : (b : B) → fiber∙ (i' b) →∙ fiber∙ (i b))
  (right : (b : B) → fiber∙ (j' b) →∙ fiber∙ (j b))
  (target : (b : B) → fiber∙ (s b) →∙ fiber∙ (s' b))
  (μ : (b : B) → fiber∙ (i b) ⋀∙ fiber∙ (j b) →∙ Ω (fiber∙ (s b))) where
  private
    module P = Dependent.Pairing B X₁ X₀ Y₁ Y₀ Z₁ Z₀ i j s μ
    module L = Natural.FiberMap B X₁' X₀' X₁ X₀ i' i left
    module R = Natural.FiberMap B Y₁' Y₀' Y₁ Y₀ j' j right
    module T = Natural.FiberMap B Z₁ Z₀ Z₁' Z₀' s s' target
    module E = Natural.Loops B Z₁' Z₀' s'

  pointwise : (b : B) → fiber∙ (i' b) ⋀∙ fiber∙ (j' b) →∙ Ω (fiber∙ (s' b))
  pointwise b = Ω→ (target b) ∘∙ (μ b ∘∙ (left b ⋀→∙ right b))

  private
    module Q = Dependent.Pairing B X₁' X₀' Y₁' Y₀' Z₁' Z₀' i' j' s' pointwise

  assembled : fiber∙ L.X.sections ⋀∙ fiber∙ R.X.sections →∙ Ω (fiber∙ T.Y.sections)
  assembled = Q.pairing

  whole : fiber∙ L.X.sections ⋀∙ fiber∙ R.X.sections →∙ Ω (fiber∙ T.Y.sections)
  whole = Ω→ T.section-map ∘∙ (P.pairing ∘∙ (L.section-map ⋀→∙ R.section-map))

  comparison : whole ≡ assembled
  comparison = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x y → E.ext _ _ λ b →
    T.loop-value
      (fst P.pairing (inr (fst L.section-map x , fst R.section-map y))) b
