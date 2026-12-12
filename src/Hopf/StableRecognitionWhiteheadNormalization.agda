{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; invGroupEquiv; GroupEquiv→GroupHom;
         GroupIso→GroupEquiv; invGroupIso)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom; AbGroupEquiv; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω^→∘∙)
open import Cubical.Homotopy.Group.Base using (π; π'; πGr; πHom; πIso; π'Gr≅πGr; π'∘∙Hom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; Iso→EMIso)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Sphere.EMEval as Eval
import Hopf.StableRecognitionWhiteheadCoefficients as Coefficients

-- The chosen EM coordinate is the library's actual sphere evaluation,
-- transported to iterated-loop π.  EMDetect's alternative loop coordinate
-- differs by the explicitly recorded Eval.eval-orientation automorphism.
canonical : (C : AbGroup ℓ-zero) (n : ℕ)
  → GroupEquiv (πGr (suc n) (EM∙ C (suc (suc n)))) (AbGroup→Group C)
canonical = Eval.EM-eval-loop-equiv

em-map : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (n : ℕ)
  → EM∙ C (suc (suc n)) →∙ EM∙ D (suc (suc n))
em-map φ n = inducedFun-EM φ (suc (suc n)) , refl

π-compose : {X Y Z : Pointed₀} (n : ℕ) (g : Y →∙ Z) (f : X →∙ Y)
  (x : π (suc n) X)
  → fst (πHom n (g ∘∙ f)) x ≡ fst (πHom n g) (fst (πHom n f) x)
π-compose n g f = ST.elim (λ _ → ST.isSetPathImplicit)
  (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (Ω^→∘∙ (suc n) g f)) p))

-- Naturality is proved for this very coordinate and for the actual
-- EM functor, rather than inferred from the abstract group types.
canonical-natural : (C D : AbGroup ℓ-zero) (φ : AbGroupHom C D) (n : ℕ)
  (x : π (suc (suc n)) (EM∙ C (suc (suc n))))
  → fst (fst (canonical D n)) (fst (πHom (suc n) (em-map φ n)) x)
    ≡ fst φ (fst (fst (canonical C n)) x)
canonical-natural C D φ n x =
    cong (fst (fst (canonical D n)) ∘ fst (πHom (suc n) (em-map φ n)))
      (sym (Iso.sec (fst source) x))
  ∙ cong (fst (fst (canonical D n)))
      (sym (Eval.π-sphere-natural (suc n) (em-map φ n) (Iso.inv (fst source) x)))
  ∙ cong (fst (fst (Eval.sphere-equiv D n)))
      (Iso.ret (fst target) (fst (π'∘∙Hom (suc n) (em-map φ n)) (Iso.inv (fst source) x)))
  ∙ sphere-natural (Iso.inv (fst source) x)
  where
  source = π'Gr≅πGr (suc n) (EM∙ C (suc (suc n)))
  target = π'Gr≅πGr (suc n) (EM∙ D (suc (suc n)))

  sphere-natural : (y : π' (suc (suc n)) (EM∙ C (suc (suc n))))
    → fst (fst (Eval.sphere-equiv D n)) (fst (π'∘∙Hom (suc n) (em-map φ n)) y)
      ≡ fst φ (fst (fst (Eval.sphere-equiv C n)) y)
  sphere-natural = ST.elim (λ _ → isProp→isSet (AbGroupStr.is-set (snd D) _ _))
    (λ a → Eval.sphere-coeff-nat C D φ (suc n) ST.∣ fst a ∣₂)

module Normalize (C : AbGroup ℓ-zero) (n : ℕ) (X : Pointed₀)
  (raw : X ≃∙ EM∙ C (suc (suc n)))
  (wanted : GroupEquiv (πGr (suc n) X) (AbGroup→Group C)) where

  raw-action : GroupEquiv (πGr (suc n) X) (AbGroup→Group C)
  raw-action = compGroupEquiv (πIso raw (suc n)) (canonical C n)

  correction : AbGroupEquiv C C
  correction = compGroupEquiv (invGroupEquiv raw-action) wanted

  change : EM∙ C (suc (suc n)) ≃∙ EM∙ C (suc (suc n))
  change = isoToEquiv (Iso→EMIso correction (suc (suc n))) , refl

  normalized : X ≃∙ EM∙ C (suc (suc n))
  normalized = compEquiv∙ raw change

  normalized-action : (x : π (suc (suc n)) X)
    → fst (fst (canonical C n)) (fst (πHom (suc n) (≃∙map normalized)) x)
      ≡ fst (fst wanted) x
  normalized-action x =
      cong (fst (fst (canonical C n)))
        (π-compose (suc n) (≃∙map change) (≃∙map raw) x)
    ∙ canonical-natural C C (GroupEquiv→GroupHom correction) n
        (fst (πHom (suc n) (≃∙map raw)) x)
    ∙ cong (fst (fst wanted)) (retEq (fst raw-action) x)

-- This instantiation closes the automorphism issue for every actual
-- mapping-space layer used in the finite Serre window (a >= 3).
module MappingLayer (A : Type) (n q : ℕ) where
  module C = Coefficients.MappingLayer A (suc n) q

  desired : GroupEquiv (πGr (suc n) (C.L.Layer , C.L.layer-point))
    (AbGroup→Group (E.coHomGr q ℤ/2 A))
  desired = GroupIso→GroupEquiv (invGroupIso C.actual-coefficient)

  module Normal = Normalize (E.coHomGr q ℤ/2 A) n (C.L.Layer , C.L.layer-point)
    (invEquiv∙ C.layer-EM) desired

  -- Preserve the specified coefficient equation while preventing a user
  -- of this equivalence from unfolding the entire recognition proof.
  abstract
    layer-to-EM : (C.L.Layer , C.L.layer-point) ≃∙ EM∙ (E.coHomGr q ℤ/2 A) (suc (suc n))
    layer-to-EM = Normal.normalized

    coefficient-normalization : (x : π (suc (suc n)) (C.L.Layer , C.L.layer-point))
      → fst (fst (canonical (E.coHomGr q ℤ/2 A) n))
          (fst (πHom (suc n) (≃∙map layer-to-EM)) x)
        ≡ Iso.inv (fst C.actual-coefficient) x
    coefficient-normalization = Normal.normalized-action
