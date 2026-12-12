{-# OPTIONS --safe #-}
module Hopf.StableRecognitionLinearCoordinateComposition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionExactCoupleCoordinates

module Over {ℓ : Level} {R : Ring ℓ} where
  move : {A B : LeftModule R ℓ} → A ≡ B → fst A → fst B
  move p = fst (LinearIso.forward (path-iso p))

  as-subst : {A B : LeftModule R ℓ} (p : A ≡ B) (x : fst A)
    → move p x ≡ subst fst p x
  as-subst {A} p = J (λ B p → (x : fst A) → move p x ≡ subst fst p x)
    (λ x → cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl A)
      ∙ sym (substRefl {B = λ (M : LeftModule R ℓ) → fst M} {x = A} x)) p

  composite : {A B C : LeftModule R ℓ} (p : A ≡ B) (q : B ≡ C) (x : fst A)
    → move q (move p x) ≡ move (p ∙ q) x
  composite p q x = cong (move q) (as-subst p x)
    ∙ as-subst q (subst fst p x) ∙ sym (substComposite fst p q x)
    ∙ sym (as-subst (p ∙ q) x)
