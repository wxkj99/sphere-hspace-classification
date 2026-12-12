{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSectionLoopEvaluation where

-- Evaluation after the actual finite section-loop transpose agrees
-- with iterated pointed evaluation, including its loop corrections.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections

module At (B : Type) (X : B → Pointed₀) where
  evaluate : (k : ℕ) (b : B) → Πᵘ∙ B (λ z → (Ω^ k) (X z)) →∙ (Ω^ k) (X b)
  evaluate k b = (λ f → f b) , refl

  private
    step : (k : ℕ) (b : B)
      → evaluate (suc k) b ∘∙ ≃∙map (Sections.section-loop B (λ z → (Ω^ k) (X z)))
        ≡ Ω→ (evaluate k b)
    step k b = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p i j → doubleCompPath-filler refl (λ t → p t b) refl i j)

  comparison : (k : ℕ) (b : B)
    → evaluate k b ∘∙ ≃∙map (Sections.section-loops k B X) ≡ Ω^→ k (evaluate 0 b)
  comparison zero b = ∘∙-idˡ (evaluate 0 b)
  comparison (suc k) b =
    sym (∘∙-assoc (evaluate (suc k) b)
      (≃∙map (Sections.section-loop B (λ z → (Ω^ k) (X z))))
      (Ω→ (≃∙map (Sections.section-loops k B X))))
    ∙ cong (_∘∙ Ω→ (≃∙map (Sections.section-loops k B X))) (step k b)
    ∙ sym (Ω→∘∙ (evaluate k b) (≃∙map (Sections.section-loops k B X)))
    ∙ cong Ω→ (comparison k b)

  value : (k : ℕ) (b : B) (p : typ ((Ω^ k) (Πᵘ∙ B X)))
    → fst (fst (Sections.section-loops k B X)) p b ≡ fst (Ω^→ k (evaluate 0 b)) p
  value k b p = cong (λ f → fst f p) (comparison k b)
