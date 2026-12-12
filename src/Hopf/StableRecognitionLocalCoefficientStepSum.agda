{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLocalCoefficientStepSum where

-- The same actual Local coefficient step in literal a+q degrees.
-- Both original coefficientGroupIso-sum coordinates, their Nat casts,
-- and the library GrIso-πΩ-π are kept unchanged.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; GrIso-πΩ-π)
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCoefficientStep as Step
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionFiniteDecoderStep as Finite

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module H = Local.At B C
    module S = Step.At B C

    module Degree (a q : ℕ) where
      lower-degree : Height.height (suc a) q ≡ suc a + q
      lower-degree = Height.height-sum (suc a) q

      Lower Upper : ℕ → Type
      Lower d = GroupIso (πGr a (H.Cochains d)) (AbGroup→Group (H.group q))
      Upper d = GroupIso (πGr (suc a) (H.Cochains d)) (AbGroup→Group (H.group q))

      lower-path : PathP (λ i → Lower (lower-degree i))
        (H.coefficientGroupIso a q) (H.coefficientGroupIso-sum a q)
      lower-path = subst-filler Lower lower-degree (H.coefficientGroupIso a q)

      upper-end : subst (λ d → Upper (suc d)) lower-degree (S.higher-coordinate a q)
        ≡ H.coefficientGroupIso-sum (suc a) q
      upper-end = sym (substComposite Upper (Finite.height-suc (suc a) q)
          (cong suc lower-degree) (H.coefficientGroupIso (suc a) q))
        ∙ cong (λ p → subst Upper p (H.coefficientGroupIso (suc a) q))
          (isSetℕ _ _ (Finite.height-suc (suc a) q ∙ cong suc lower-degree)
            (Height.height-sum (suc (suc a)) q))

      upper-path : PathP (λ i → Upper (suc (lower-degree i)))
        (S.higher-coordinate a q) (H.coefficientGroupIso-sum (suc a) q)
      upper-path = toPathP upper-end

      formula : (x : π (suc a) (Ω (H.Cochains (suc (suc a + q)))))
        → Iso.fun (fst (H.coefficientGroupIso-sum (suc a) q))
            (Iso.fun (fst (GrIso-πΩ-π {A = H.Cochains (suc (suc a + q))} a)) x)
          ≡ Iso.fun (fst (H.coefficientGroupIso-sum a q))
            (fst (πHom a (≃∙map (H.step (suc a + q)))) x)
      formula = transport
        (λ i → (x : π (suc a) (Ω (H.Cochains (suc (lower-degree i)))))
          → Iso.fun (fst (upper-path i))
              (Iso.fun (fst (GrIso-πΩ-π {A = H.Cochains (suc (lower-degree i))} a)) x)
            ≡ Iso.fun (fst (lower-path i))
              (fst (πHom a (≃∙map (H.step (lower-degree i)))) x))
        (S.step-coordinate a q)

  step-coordinate-sum : (a q : ℕ)
    (x : π (suc a) (Ω (H.Cochains (suc (suc a + q)))))
    → Iso.fun (fst (H.coefficientGroupIso-sum (suc a) q))
        (Iso.fun (fst (GrIso-πΩ-π {A = H.Cochains (suc (suc a + q))} a)) x)
      ≡ Iso.fun (fst (H.coefficientGroupIso-sum a q))
        (fst (πHom a (≃∙map (H.step (suc a + q)))) x)
  step-coordinate-sum = Degree.formula
