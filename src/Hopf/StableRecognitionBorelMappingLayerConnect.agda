{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingLayerConnect where

-- Compute the specified adjacent-layer coefficient on the ACTUAL
-- basic connecting map.  The integral LES sign is retained until
-- it reaches the genuine exponent-two cohomology coefficient group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group using (Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; GroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (invGroupIso; compGroupIso; GroupIso→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Cubical.Homotopy.Group.LES as LES
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionWhiteheadCoefficients as Coefficients
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLoopSignHomotopy as Signs
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Field

-- Preserve the exact forward homomorphism while deriving its inverse
-- from two specified, already proved coordinates.
specified-iso : {G H C : Group ℓ-zero}
  (source : GroupIso G C) (target : GroupIso H C) (f : GroupHom G H)
  → ((x : fst G) → Iso.fun (fst target) (fst f x) ≡ Iso.fun (fst source) x)
  → GroupIso G H
Iso.fun (fst (specified-iso source target f square)) = fst f
Iso.inv (fst (specified-iso source target f square)) y =
  Iso.inv (fst source) (Iso.fun (fst target) y)
Iso.sec (fst (specified-iso source target f square)) y =
  isoFunInjective (fst target) _ _
    (square (Iso.inv (fst source) (Iso.fun (fst target) y))
      ∙ Iso.sec (fst source) (Iso.fun (fst target) y))
Iso.ret (fst (specified-iso source target f square)) x =
  isoFunInjective (fst source) _ _
    (Iso.sec (fst source) (Iso.fun (fst target) (fst f x)) ∙ square x)
snd (specified-iso source target f square) = snd f

module At (A : Type) (n q : ℕ) where
  private
    module C = Coefficients.MappingLayer A (suc n) q
    module B = Sign.At (C.C.T.transition∙ C.a)
    module F = Two.At ℤ/2 Field.field-double
    module T = Two.At (Cohomology.coHomGr q ℤ/2 A) (F.cohomology-double A q)

  Lower Layer : Pointed₀
  Lower = C.C.T.space∙ C.a
  Layer = C.L.Layer , C.L.layer-point

  coefficient : GroupIso (πGr (suc n) Layer)
    (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
  coefficient = invGroupIso C.actual-coefficient

  lower-coefficient : GroupIso (πGr (suc (suc n)) Lower)
    (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
  lower-coefficient = compGroupIso C.C.cover-groupIso
    (C.Coeff.coefficientGroupIso (suc (suc n)) q)

  connect : Ω Lower →∙ Layer
  connect = Boundary.basic (C.C.T.transition∙ C.a)

  private
    boundary-value : (x : fst (πGr (suc (suc n)) Lower))
      → Iso.fun (fst coefficient)
          (fst (LES.πLES.B→fib (C.C.T.transition∙ C.a) (suc n)) x)
        ≡ Iso.fun (fst lower-coefficient) x
    boundary-value x = cong (Iso.fun (fst lower-coefficient))
      (Iso.ret (fst C.C.boundary-groupIso) x)

    coefficient-sign : (negative : Bool) (x : fst (πGr (suc n) Layer))
      → Iso.fun (fst coefficient) (Sign.sign negative (πGr (suc n) Layer) x)
        ≡ Iso.fun (fst coefficient) x
    coefficient-sign false x = refl
    coefficient-sign true x = Signs.homomorphic true (GroupIso→GroupHom coefficient) x
      ∙ T.inverse-fixed (Iso.fun (fst coefficient) x)

  opaque
    formula : (x : fst (πGr (suc n) (Ω Lower)))
      → Iso.fun (fst coefficient) (fst (πHom (suc n) connect) x)
        ≡ Iso.fun (fst lower-coefficient)
          (Iso.fun (fst (GrIso-πΩ-π {A = Lower} (suc n))) x)
    formula x = sym (coefficient-sign (Sign.odd (suc n)) (fst (πHom (suc n) connect) x))
      ∙ cong (Iso.fun (fst coefficient)) (sym (B.boundary-coordinate (suc n) x))
      ∙ boundary-value (Iso.fun (fst (GrIso-πΩ-π {A = Lower} (suc n))) x)

  loop-lower-coefficient : GroupIso (πGr (suc n) (Ω Lower))
    (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
  loop-lower-coefficient = compGroupIso (GrIso-πΩ-π {A = Lower} (suc n)) lower-coefficient

  connect-isomorphism : GroupIso (πGr (suc n) (Ω Lower)) (πGr (suc n) Layer)
  connect-isomorphism = specified-iso loop-lower-coefficient coefficient
    (πHom (suc n) connect) formula
