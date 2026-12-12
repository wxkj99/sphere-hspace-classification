{-# OPTIONS --safe #-}
module Hopf.StableRecognitionLinearRepresentativeNaturality where

-- Generic representative transport: the actual geometry is supplied
-- only at the final instantiation, so elaboration does not unfold it
-- throughout a cancellation proof.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)

module JRepresentative {ℓ : Level} {R : Ring ℓ}
  {P₀ E₀ P E L : LeftModule R ℓ}
  (j₀ : LeftModuleHom P₀ E₀) (j : LeftModuleHom P E)
  (J : LeftModuleHom P L) (u : LeftModuleHom L E) (r : LeftModuleHom L E₀)
  (p : LinearIso P₀ P) (e : LinearIso E₀ E)
  (j-square : ∀ x → fst (LinearIso.forward e) (fst j₀ x)
    ≡ fst j (fst (LinearIso.forward p) x))
  (r-square : ∀ x → fst (LinearIso.forward e) (fst r x) ≡ fst u x)
  (uJ : ∀ x → fst u (fst J x) ≡ fst j x) where

  value : ∀ x → fst r (fst J x) ≡ fst j₀ (fst (LinearIso.backward p) x)
  value x = sym (LinearIso.retract e (fst r (fst J x)))
    ∙ cong (fst (LinearIso.backward e))
      (r-square (fst J x) ∙ uJ x
        ∙ sym (cong (fst j) (LinearIso.section p x))
        ∙ sym (j-square (fst (LinearIso.backward p) x)))
    ∙ LinearIso.retract e (fst j₀ (fst (LinearIso.backward p) x))

module LiftRepresentative {ℓ : Level} {R : Ring ℓ}
  {A₀ B₀ E₀ A B E L : LeftModule R ℓ}
  (t₀ : LeftModuleHom A₀ B₀) (k₀ : LeftModuleHom E₀ B₀)
  (t : LeftModuleHom A B) (k : LeftModuleHom E B)
  (K : LeftModuleHom L A) (u : LeftModuleHom L E) (r : LeftModuleHom L E₀)
  (a : LinearIso A₀ A) (b : LinearIso B₀ B) (e : LinearIso E₀ E)
  (t-square : ∀ x → fst t (fst (LinearIso.forward a) x)
    ≡ fst (LinearIso.forward b) (fst t₀ x))
  (k-square : ∀ x → fst k (fst (LinearIso.forward e) x)
    ≡ fst (LinearIso.forward b) (fst k₀ x))
  (r-square : ∀ x → fst (LinearIso.forward e) (fst r x) ≡ fst u x)
  (ku : ∀ x → fst k (fst u x) ≡ fst t (fst K x))
  (chosen : fst L → fst A₀)
  (chosen-value : ∀ x → fst (LinearIso.forward a) (chosen x) ≡ fst K x) where

  value : ∀ x → fst t₀ (chosen x) ≡ fst k₀ (fst r x)
  value x = sym (LinearIso.retract b (fst t₀ (chosen x)))
    ∙ cong (fst (LinearIso.backward b))
      (sym (t-square (chosen x)) ∙ cong (fst t) (chosen-value x)
        ∙ sym (ku x) ∙ sym (cong (fst k) (r-square x)) ∙ k-square (fst r x))
    ∙ LinearIso.retract b (fst k₀ (fst r x))
