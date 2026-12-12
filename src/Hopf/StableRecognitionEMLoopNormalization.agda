{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionEMLoopNormalization where

-- Sphere evaluation and the actual iterated EM loop decoder agree
-- on EVERY exponent-two coefficient group.  The proof compares both
-- natural coordinates on the image of each specified F2 scalar map.
-- It does not assume an evaluation orientation, a basis, or choice.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionEMLoopCoefficient as Loop
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionLocalCohomologyNaturality as Natural
import Hopf.StableRecognitionBorelCoefficientScalars as Scalar
import Hopf.StableRecognitionCohomologyExponentTwo as Two

private
  named-map : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (n : ℕ)
    → Natural.em-map φ (suc (suc n)) ≡ Normalization.em-map φ n
  named-map {D = D} φ n = →∙Homogeneous≡ (isHomogeneousEM {G = D} (suc (suc n))) refl

  standard-natural : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (n : ℕ)
    (x : π (suc (suc n)) (EM∙ C (suc (suc n))))
    → Iso.fun (fst (Loop.native D (suc n))) (fst (πHom (suc n) (Normalization.em-map φ n)) x)
      ≡ fst φ (Iso.fun (fst (Loop.native C (suc n))) x)
  standard-natural {D = D} φ n x =
    cong (λ f → Iso.fun (fst (Loop.native D (suc n))) (fst (πHom (suc n) f) x))
      (sym (named-map φ n))
    ∙ Loop.native-natural φ (suc n) x

module At (C : AbGroup ℓ-zero) (two : Two.ExponentTwo C) (n : ℕ) where
  private
    module S = Scalar.At C two

    standard : GroupIso (πGr (suc n) (EM∙ C (suc (suc n)))) (AbGroup→Group C)
    standard = Loop.native C (suc n)

    standard-two : GroupIso (πGr (suc n) (EM∙ ℤ/2 (suc (suc n)))) (AbGroup→Group ℤ/2)
    standard-two = Loop.native ℤ/2 (suc n)

    sphere-two : GroupIso (πGr (suc n) (EM∙ ℤ/2 (suc (suc n)))) (AbGroup→Group ℤ/2)
    sphere-two = GroupEquiv→GroupIso (Normalization.canonical ℤ/2 n)

    generator : π (suc (suc n)) (EM∙ ℤ/2 (suc (suc n)))
    generator = Iso.inv (fst standard-two) one2

    scalar : π (suc (suc n)) (EM∙ C (suc (suc n))) → AbGroupHom ℤ/2 C
    scalar x = S.scalar (Iso.fun (fst standard) x)

    scalar-lift : π (suc (suc n)) (EM∙ C (suc (suc n)))
      → π (suc (suc n)) (EM∙ C (suc (suc n)))
    scalar-lift x = fst (πHom (suc n) (Normalization.em-map (scalar x) n)) generator

    lift-value : (x : π (suc (suc n)) (EM∙ C (suc (suc n)))) → scalar-lift x ≡ x
    lift-value x = isoFunInjective (fst standard) _ _
      (standard-natural (scalar x) n generator
        ∙ cong (fst (scalar x)) (Iso.sec (fst standard-two) one2))

  sphere-to-loop : (x : π (suc (suc n)) (EM∙ C (suc (suc n))))
    → fst (fst (Normalization.canonical C n)) x ≡ Iso.fun (fst (Loop.native C (suc n))) x
  sphere-to-loop x = cong (fst (fst (Normalization.canonical C n))) (sym (lift-value x))
    ∙ Normalization.canonical-natural ℤ/2 C (scalar x) n generator
    ∙ cong (fst (scalar x))
      (Scalar.scalar-coordinates-unique sphere-two standard-two generator
        ∙ Iso.sec (fst standard-two) one2)

private
  field-two : Two.ExponentTwo ℤ/2
  field-two = ℤ/2-elim refl refl

-- The actual mapping-space layers use these coefficients, in every
-- fiber degree including zero.  Their existing normalization now has
-- the concrete standard decoder equation needed for offset changes.
module Mapping (A : Type) (n q : ℕ) where
  private
    C = E.coHomGr q ℤ/2 A
    module T = Two.At ℤ/2 field-two
    module N = Normalization.MappingLayer A n q
    module L = At C (T.cohomology-double A q) n

  standard-normalization : (x : π (suc (suc n)) (N.C.L.Layer , N.C.L.layer-point))
    → Iso.fun (fst (Loop.native C (suc n)))
        (fst (πHom (suc n) (≃∙map N.layer-to-EM)) x)
      ≡ Iso.inv (fst N.C.actual-coefficient) x
  standard-normalization x = sym (L.sphere-to-loop
      (fst (πHom (suc n) (≃∙map N.layer-to-EM)) x))
    ∙ N.coefficient-normalization x
