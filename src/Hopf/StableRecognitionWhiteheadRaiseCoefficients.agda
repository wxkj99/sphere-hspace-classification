{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseCoefficients where

-- The actual pointwise layer raise preserves the specified cohomology
-- coefficient.  This composes the real cover-projection square, the
-- real recursive LES boundary square, and the exact Mapping decoder.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso; invGroupIso)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCoefficientStep as Decoder
import Hopf.StableRecognitionFiniteDecoderStep as Finite
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadCoefficients as Coefficients
import Hopf.StableRecognitionWhiteheadRaiseProjection as Projection
import Hopf.StableRecognitionWhiteheadRaiseLayers as Raise

private
  cover-projection : (Y : Pointed₀) (n : ℕ)
    (x : π (suc (suc n)) (Tower.At.space∙ Y (suc (suc n))))
    → Iso.fun (fst (Coefficients.At.cover-groupIso Y n)) x
      ≡ fst (πHom (suc n) (Tower.At.projection Y (suc (suc n)))) x
  cover-projection Y n x = funExt⁻
    (cong ST.map (cong fst (LES.Ω^fibf→A≡ (suc (suc n)) (Coefficients.At.unit Y n)))) x

module At (A : Type) (n q : ℕ) where
  a h M : ℕ
  a = suc (suc (suc n))
  h = suc (suc n)
  M = Mapping.height a q

  private
    module S = Coefficients.MappingLayer A (suc n) q
    module T = Coefficients.At (Mapping.Mapping A (suc M)) h
    module P = Projection.MappingAt A M a
    module L = Raise.At A M a
    module D = Decoder.At A
    module C = Mapping.At A

  source-coefficient : GroupIso (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
    (πGr (suc n) (fiber∙ L.source))
  source-coefficient = S.actual-coefficient

  target-coefficient : GroupIso (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
    (πGr h (fiber∙ L.target))
  target-coefficient = compGroupIso (invGroupIso (D.higher-coordinate h q)) T.coefficient-to-layer

  private
    cover-square : (x : π (suc h) (S.C.T.space∙ a))
      → Iso.fun (fst T.cover-groupIso) (P.cover-coordinate h x)
        ≡ P.mapping-coordinate h (Iso.fun (fst S.C.cover-groupIso) x)
    cover-square x = cover-projection (Mapping.Mapping A (suc M)) h (P.cover-coordinate h x)
      ∙ P.group-square h x
      ∙ cong (P.mapping-coordinate h) (sym (cover-projection S.Y (suc n) x))

    inverse-cover : (x : π (suc h) S.Y)
      → P.cover-coordinate h (Iso.inv (fst S.C.cover-groupIso) x)
        ≡ Iso.inv (fst T.cover-groupIso) (P.mapping-coordinate h x)
    inverse-cover x = isoFunInjective (fst T.cover-groupIso) _ _
      (cover-square (Iso.inv (fst S.C.cover-groupIso) x)
        ∙ cong (P.mapping-coordinate h) (Iso.sec (fst S.C.cover-groupIso) x)
        ∙ sym (Iso.sec (fst T.cover-groupIso) (P.mapping-coordinate h x)))

    inverse-mapping : (x : Cohomology.coHom q ℤ/2 A)
      → P.mapping-coordinate h (Iso.inv (fst (C.coefficientGroupIso h q)) x)
        ≡ Iso.inv (fst (D.higher-coordinate h q)) x
    inverse-mapping x = isoFunInjective (fst (D.higher-coordinate h q)) _ _
      (D.raise-recursive h q (Iso.inv (fst (C.coefficientGroupIso h q)) x)
        ∙ Iso.sec (fst (C.coefficientGroupIso h q)) x
        ∙ sym (Iso.sec (fst (D.higher-coordinate h q)) x))

  coefficient-square : (x : Cohomology.coHom q ℤ/2 A)
    → Iso.fun (fst (L.coordinate (suc n))) (Iso.fun (fst source-coefficient) x)
      ≡ Iso.fun (fst target-coefficient) x
  coefficient-square x = L.boundary-square (suc n)
      (Iso.inv (fst S.C.cover-groupIso) (Iso.inv (fst (C.coefficientGroupIso h q)) x))
    ∙ cong (Iso.fun (fst T.boundary-groupIso))
        (inverse-cover (Iso.inv (fst (C.coefficientGroupIso h q)) x))
    ∙ cong (λ y → Iso.fun (fst T.boundary-groupIso) (Iso.inv (fst T.cover-groupIso) y))
        (inverse-mapping x)

  inverse-square : (x : π (suc (suc n)) (fiber∙ L.source))
    → Iso.inv (fst target-coefficient) (Iso.fun (fst (L.coordinate (suc n))) x)
      ≡ Iso.inv (fst source-coefficient) x
  inverse-square x =
    cong (λ y → Iso.inv (fst target-coefficient) (Iso.fun (fst (L.coordinate (suc n))) y))
      (sym (Iso.sec (fst source-coefficient) x))
    ∙ cong (Iso.inv (fst target-coefficient))
      (coefficient-square (Iso.inv (fst source-coefficient) x))
    ∙ Iso.ret (fst target-coefficient) (Iso.inv (fst source-coefficient) x)

  degree : Mapping.height (suc a) q ≡ suc M
  degree = Finite.height-suc a q

  -- Identify the target with the ORIGINAL next-height coefficient iso,
  -- transported as a whole.  This is needed by the normalized EM map;
  -- it is not merely another isomorphism between the same groups.
  target-path : PathP
    (λ i → GroupIso (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
      (πGr h (Layers.At.Layer (Mapping.Mapping A (degree i)) (suc a)
        , Layers.At.layer-point (Mapping.Mapping A (degree i)) (suc a))))
    (Coefficients.MappingLayer.actual-coefficient A h q) target-coefficient
  target-path i = compGroupIso (invGroupIso (mapping-path i))
    (Coefficients.At.coefficient-to-layer (Mapping.Mapping A (degree i)) h)
    where
    mapping-path : PathP
      (λ i → GroupIso (πGr (suc h) (Mapping.Mapping A (degree i)))
        (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A)))
      (C.coefficientGroupIso (suc h) q) (D.higher-coordinate h q)
    mapping-path = subst-filler
      (λ d → GroupIso (πGr (suc h) (Mapping.Mapping A d))
        (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A)))
      degree (C.coefficientGroupIso (suc h) q)
