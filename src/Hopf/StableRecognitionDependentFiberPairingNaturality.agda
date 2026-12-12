{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDependentFiberPairingNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionDependentFiberPairing as Dependent

module Loops (B : Type) (X₁ X₀ : B → Pointed₀)
  (f : (b : B) → X₁ b →∙ X₀ b) where
  module X = Dependent.Map B X₁ X₀ f

  ext : (p q : typ (Ω (fiber∙ X.sections)))
    → ((b : B) → Path (typ (Ω (fiber∙ (f b))))
        (λ i → fst (X.evaluate b) (p i))
        (λ i → fst (X.evaluate b) (q i))) → p ≡ q
  ext p q h r i = fst X.assemble (λ b → h b r i)

module FiberMap (B : Type) (X₁ X₀ Y₁ Y₀ : B → Pointed₀)
  (f : (b : B) → X₁ b →∙ X₀ b) (g : (b : B) → Y₁ b →∙ Y₀ b)
  (h : (b : B) → fiber∙ (f b) →∙ fiber∙ (g b)) where
  module X = Dependent.Map B X₁ X₀ f
  module Y = Dependent.Map B Y₁ Y₀ g

  section-map : fiber∙ X.sections →∙ fiber∙ Y.sections
  fst section-map x = fst Y.assemble (λ b → fst (h b) (fst (X.evaluate b) x))
  snd section-map i = fst Y.assemble (λ b → snd (h b) i)

  -- The nontrivial point paths of h are retained in the two outer
  -- conjugating edges of Ω→.  Evaluation preserves the full square.
  loop-value : (p : typ (Ω (fiber∙ X.sections))) (b : B)
    → (λ i → fst (Y.evaluate b) (fst (Ω→ section-map) p i))
      ≡ fst (Ω→ (h b)) (λ i → fst (X.evaluate b) (p i))
  loop-value p b = cong-∙∙ (fst (Y.evaluate b))
    (sym (snd section-map)) (cong (fst section-map) p) (snd section-map)

module Pairing (B : Type)
  (X₁ X₀ Y₁ Y₀ Z₁ Z₀ X₁' X₀' Y₁' Y₀' Z₁' Z₀' : B → Pointed₀)
  (i : (b : B) → X₁ b →∙ X₀ b) (j : (b : B) → Y₁ b →∙ Y₀ b)
  (s : (b : B) → Z₁ b →∙ Z₀ b)
  (i' : (b : B) → X₁' b →∙ X₀' b) (j' : (b : B) → Y₁' b →∙ Y₀' b)
  (s' : (b : B) → Z₁' b →∙ Z₀' b)
  (left : (b : B) → fiber∙ (i b) →∙ fiber∙ (i' b))
  (right : (b : B) → fiber∙ (j b) →∙ fiber∙ (j' b))
  (target : (b : B) → fiber∙ (s b) →∙ fiber∙ (s' b))
  (μ : (b : B) → fiber∙ (i b) ⋀∙ fiber∙ (j b) →∙ Ω (fiber∙ (s b)))
  (ν : (b : B) → fiber∙ (i' b) ⋀∙ fiber∙ (j' b) →∙ Ω (fiber∙ (s' b)))
  (pointwise : (b : B) → Ω→ (target b) ∘∙ μ b
    ≡ ν b ∘∙ (left b ⋀→∙ right b)) where

  module P = Dependent.Pairing B X₁ X₀ Y₁ Y₀ Z₁ Z₀ i j s μ
  module Q = Dependent.Pairing B X₁' X₀' Y₁' Y₀' Z₁' Z₀' i' j' s' ν
  module L = FiberMap B X₁ X₀ X₁' X₀' i i' left
  module R = FiberMap B Y₁ Y₀ Y₁' Y₀' j j' right
  module T = FiberMap B Z₁ Z₀ Z₁' Z₀' s s' target
  module E = Loops B Z₁' Z₀' s'

  compatibility : Ω→ T.section-map ∘∙ P.pairing
    ≡ Q.pairing ∘∙ (L.section-map ⋀→∙ R.section-map)
  compatibility = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ x y →
    E.ext _ _ λ b → T.loop-value (fst P.pairing (inr (x , y))) b
      ∙ cong (λ h → fst h (inr (fst (P.X.evaluate b) x , fst (P.Y.evaluate b) y)))
          (pointwise b)
