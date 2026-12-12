{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionCoordinateShift where

-- Literal pointwise EM casts commute with the original Local last step.
-- This controls the target carry of the ACTUAL relative section square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω→; Ω→∘∙)
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelLocalSumCoordinates as Sum

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C
    module T = Transport.At B C
    module S = Sum.At B C

  opaque
    step : {h H : ℕ} (e : h ≡ H)
      → T.cast e ∘∙ ≃∙map (L.step h)
        ≡ ≃∙map (L.step H) ∘∙ Ω→ (T.cast (cong suc e))
    step {h} = J
      (λ H e → T.cast e ∘∙ ≃∙map (L.step h)
        ≡ ≃∙map (L.step H) ∘∙ Ω→ (T.cast (cong suc e)))
      (cong (_∘∙ ≃∙map (L.step h)) (T.cast-refl h)
       ∙ ∘∙-idʳ (≃∙map (L.step h))
       ∙ sym (cong (≃∙map (L.step h) ∘∙_) (S.loops-cast-refl 1 (suc h))
           ∙ ∘∙-idˡ (≃∙map (L.step h))))

    target : {h H : ℕ} (e : h ≡ H) (Z : Pointed₀) (f : Z →∙ L.Cochains (suc h))
      → ≃∙map (L.step H) ∘∙ Ω→ (T.cast (cong suc e) ∘∙ f)
        ≡ T.cast e ∘∙ (≃∙map (L.step h) ∘∙ Ω→ f)
    target {h} {H} e Z f =
      cong (≃∙map (L.step H) ∘∙_) (Ω→∘∙ (T.cast (cong suc e)) f)
      ∙ sym (∘∙-assoc (≃∙map (L.step H)) (Ω→ (T.cast (cong suc e))) (Ω→ f))
      ∙ cong (_∘∙ Ω→ f) (sym (step e))
      ∙ ∘∙-assoc (T.cast e) (≃∙map (L.step h)) (Ω→ f)
