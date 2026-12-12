{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionPointedMappingNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionPointedMappingLoops as Mapping

module Post (Y Z Z' : Pointed₀) (f : Z →∙ Z') where

  opaque
    step : Mapping.At.step Y Z' ∘∙ Ω→ (post∘∙ Y f)
      ≡ post∘∙ Y (Ω→ f) ∘∙ Mapping.At.step Y Z
    step = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
      (funExt λ p → →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ y → cong-∙∙ (λ h → fst h y)
          (sym (snd (post∘∙ Y f))) (cong (fst (post∘∙ Y f)) p)
          (snd (post∘∙ Y f))))

transpose-post : (Y Z Z' : Pointed₀) (f : Z →∙ Z') (k : ℕ)
  → Mapping.transpose Y Z' k ∘∙ Ω^→ k (post∘∙ Y f)
    ≡ post∘∙ Y (Ω^→ k f) ∘∙ Mapping.transpose Y Z k
transpose-post Y Z Z' f zero =
  ∘∙-idʳ (post∘∙ Y f) ∙ sym (∘∙-idˡ (post∘∙ Y f))
transpose-post Y Z Z' f (suc k) =
  ∘∙-assoc (Mapping.At.step Y ((Ω^ k) Z'))
    (Ω→ (Mapping.transpose Y Z' k)) (Ω→ (Ω^→ k (post∘∙ Y f)))
  ∙ cong (Mapping.At.step Y ((Ω^ k) Z') ∘∙_)
    (sym (Ω→∘∙ (Mapping.transpose Y Z' k) (Ω^→ k (post∘∙ Y f)))
     ∙ cong Ω→ (transpose-post Y Z Z' f k)
     ∙ Ω→∘∙ (post∘∙ Y (Ω^→ k f)) (Mapping.transpose Y Z k))
  ∙ sym (∘∙-assoc (Mapping.At.step Y ((Ω^ k) Z'))
    (Ω→ (post∘∙ Y (Ω^→ k f))) (Ω→ (Mapping.transpose Y Z k)))
  ∙ cong (_∘∙ Ω→ (Mapping.transpose Y Z k))
    (Post.step Y ((Ω^ k) Z) ((Ω^ k) Z') (Ω^→ k f))
  ∙ ∘∙-assoc (post∘∙ Y (Ω^→ (suc k) f)) (Mapping.At.step Y ((Ω^ k) Z))
    (Ω→ (Mapping.transpose Y Z k))
