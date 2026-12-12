{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionPointedMappingPreNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙; rUnit)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionPointedMappingLoops as Mapping

pre : {Y Y' : Pointed₀} (f : Y' →∙ Y) (Z : Pointed₀)
  → (Y →∙ Z ∙) →∙ (Y' →∙ Z ∙)
fst (pre f Z) g = g ∘∙ f
snd (pre f Z) = ΣPathP (refl , sym (rUnit refl))

module At (Y Y' Z : Pointed₀) (f : Y' →∙ Y) where
  opaque
    step : Mapping.At.step Y' Z ∘∙ Ω→ (pre f Z)
      ≡ pre f (Ω Z) ∘∙ Mapping.At.step Y Z
    step = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
      (funExt λ p → →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ y →
          cong-∙∙ (λ h → fst h y) (sym (snd (pre f Z)))
            (cong (fst (pre f Z)) p) (snd (pre f Z))
          ∙ (λ i j → doubleCompPath-filler refl
              (λ k → fst (p k) (fst f y)) refl (~ i) j)))

transpose-pre : (Y Y' Z : Pointed₀) (f : Y' →∙ Y) (k : ℕ)
  → Mapping.transpose Y' Z k ∘∙ Ω^→ k (pre f Z)
    ≡ pre f ((Ω^ k) Z) ∘∙ Mapping.transpose Y Z k
transpose-pre Y Y' Z f zero =
  ∘∙-idʳ (pre f Z) ∙ sym (∘∙-idˡ (pre f Z))
transpose-pre Y Y' Z f (suc k) =
  ∘∙-assoc (Mapping.At.step Y' ((Ω^ k) Z))
    (Ω→ (Mapping.transpose Y' Z k)) (Ω→ (Ω^→ k (pre f Z)))
  ∙ cong (Mapping.At.step Y' ((Ω^ k) Z) ∘∙_)
    (sym (Ω→∘∙ (Mapping.transpose Y' Z k) (Ω^→ k (pre f Z)))
     ∙ cong Ω→ (transpose-pre Y Y' Z f k)
     ∙ Ω→∘∙ (pre f ((Ω^ k) Z)) (Mapping.transpose Y Z k))
  ∙ sym (∘∙-assoc (Mapping.At.step Y' ((Ω^ k) Z))
    (Ω→ (pre f ((Ω^ k) Z))) (Ω→ (Mapping.transpose Y Z k)))
  ∙ cong (_∘∙ Ω→ (Mapping.transpose Y Z k))
    (At.step Y Y' ((Ω^ k) Z) f)
  ∙ ∘∙-assoc (pre f ((Ω^ (suc k)) Z)) (Mapping.At.step Y ((Ω^ k) Z))
    (Ω→ (Mapping.transpose Y Z k))
