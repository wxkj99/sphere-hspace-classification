{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionPointedLoopNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (lUnit; lCancel)
open import Cubical.Homotopy.Loopspace using (Ω)

-- Left normalization gives a specified based map for an ordinary
-- loop-valued function.  Whenever an actual based map has the stated
-- ordinary values, it is pointed homotopic to this normalization.
module At (A B : Pointed₀) (value : typ A → typ (Ω B)) where
  normalized : A →∙ Ω B
  fst normalized a = sym (value (pt A)) ∙ value a
  snd normalized = lCancel (value (pt A))

  normalize : (f : A →∙ Ω B) → fst f ≡ value → f ≡ normalized
  normalize f h = →∙Homogeneous≡ (isHomogeneousPath (typ B) refl)
    (funExt λ a → funExt⁻ h a ∙ sym (normal-to-value a))
    where
    point-zero : value (pt A) ≡ refl
    point-zero = sym (funExt⁻ h (pt A)) ∙ snd f

    normal-to-value : (a : typ A) → fst normalized a ≡ value a
    normal-to-value a = cong (λ p → sym p ∙ value a) point-zero
      ∙ sym (lUnit (value a))
