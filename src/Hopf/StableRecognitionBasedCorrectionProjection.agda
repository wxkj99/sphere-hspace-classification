{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBasedCorrectionProjection where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙; rUnit)
open import Cubical.Foundations.Transport using (substInPaths)
import Hopf.StableRecognitionBasedSquareCompletion as Based

-- A projection of the explicitly solved point correction can be
-- computed directly.  This avoids choosing a whole higher point face
-- when the subsequent geometry only consumes this projection.
module Complete {A B C D : Pointed₀}
  (f : A →∙ B) (g : C →∙ D) (upper : A →∙ C)
  (v : typ B → typ D)
  (h : (a : typ A) → fst g (fst upper a) ≡ v (fst f a)) where
  module E = Based.Complete f g upper v h

  transported-value : E.transported-point
    ≡ sym (h (pt A)) ∙ snd (g ∘∙ upper)
  transported-value = substInPaths (λ k → k (pt A)) (λ _ → pt D)
      E.function-path (snd (g ∘∙ upper))
    ∙ cong (sym (h (pt A)) ∙_) (sym (rUnit (snd (g ∘∙ upper))))

  correction-value : E.correction ≡ sym (cong v (snd f))
    ∙ (sym (h (pt A)) ∙ snd (g ∘∙ upper))
  correction-value = cong (sym (cong v (snd f)) ∙_) transported-value

  projection : {Z : Type} (π : typ D → Z)
    → cong π E.correction
      ≡ sym (cong (λ b → π (v b)) (snd f))
        ∙ (sym (cong π (h (pt A))) ∙ cong π (snd (g ∘∙ upper)))
  projection π = cong (cong π) correction-value
    ∙ cong-∙ π (sym (cong v (snd f))) (sym (h (pt A)) ∙ snd (g ∘∙ upper))
    ∙ cong (sym (cong (λ b → π (v b)) (snd f)) ∙_)
      (cong-∙ π (sym (h (pt A))) (snd (g ∘∙ upper)))
