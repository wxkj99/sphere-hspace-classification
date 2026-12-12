{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseSectionFace where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; lUnit; assoc; lCancel)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionWhiteheadLooping as Looping
import Hopf.StableRecognitionSectionLoopSquare as Assembly
import Hopf.StableRecognitionPointedHomotopyCancellation as Cancellation

module At (B : Type) (F : B → Type) (M a : ℕ) where
  private
    module G = Looping.Sections B F
    module L (b : B) = Looping.MappingTower (F b) M
    module A = Assembly.At B
      (λ b → L.S.space∙ b (suc a)) (λ b → L.S.space∙ b a)
      (λ b → L.T.space∙ b (suc (suc a))) (λ b → L.T.space∙ b (suc a))
      (λ b → L.S.transition∙ b a) (λ b → L.T.transition∙ b (suc a))
      (λ b → ≃∙map (L.raise b (suc a))) (λ b → ≃∙map (L.raise b a))
      (λ b → L.transition-natural b a)

  assembled : Ω→ (G.transition∙ (suc M) (suc a)) ∘∙ ≃∙map (G.raise M (suc a))
    ≡ ≃∙map (G.raise M a) ∘∙ G.transition∙ M a
  assembled = A.assembled

  private
    path-at : (x : typ (G.stage∙ M (suc a)))
      → fst (Ω→ (G.transition∙ (suc M) (suc a)))
          (fst (fst (G.raise M (suc a))) x)
        ≡ fst (fst (G.raise M a)) (fst (G.transition∙ M a) x)
    path-at x = cong (λ h → fst h x) assembled

    before : (x : typ (G.stage∙ M (suc a)))
      → typ (Ω (G.stage∙ (suc M) (suc a)))
    before x = cong (fst (G.transition∙ (suc M) (suc a)))
      (fst (fst (G.raise M (suc a))) x)

    raw : (x : typ (G.stage∙ M (suc a)))
      → G.raise-transition-raw M a x ≡ rUnit (before x) ∙ path-at x
    raw x = refl

    ordinary : fst (Ω→ (G.transition∙ (suc M) (suc a)) ∘∙ ≃∙map (G.raise M (suc a)))
      ≡ fst (≃∙map (G.raise M a) ∘∙ G.transition∙ M a)
    ordinary = funExt λ x → sym (rUnit (before x)) ∙ G.raise-transition-raw M a x

  ordinary-normalization : ordinary ≡ cong fst assembled
  ordinary-normalization = Cancellation.cancel
    (λ x → rUnit (before x)) (cong fst assembled)

  face-comparison : G.raise-natural M a ≡ assembled
  face-comparison = Cancellation.pointed
    {X = G.stage∙ M (suc a)} {Y = Ω (G.stage∙ (suc M) (suc a))}
    {h = before} (isHomogeneousPath _ _) assembled (λ x → rUnit (before x))
