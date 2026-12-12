{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadLayerNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (π; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadCoefficients as Coefficients
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionEMMapFaithfulness as Faithfulness

-- The map h is arbitrary, not an equivalence.  The resulting layer map
-- is the actual map of homotopy fibers of the tower transition square.
module Precompose (A B : Type) (h : B → A) (n q : ℕ) where
  a : ℕ
  a = suc (suc (suc n))

  M : ℕ
  M = Mapping.height a q

  module P = Tower.Precompose A B h M
  module S = Coefficients.MappingLayer A (suc n) q
  module T = Coefficients.MappingLayer B (suc n) q
  module N = Fiber.Precompose A B h M a
  module NB = Boundary.Square (P.S.Space (suc a)) (P.S.Space a)
    (P.T.Space (suc a)) (P.T.Space a) (P.S.point (suc a))
    (P.S.transition a) (P.T.transition a)
    (P.map (suc a)) (P.map a) (P.transition-natural a)
  module NS = Normalization.MappingLayer A n q
  module NT = Normalization.MappingLayer B n q

  layer-map : (S.L.Layer , S.L.layer-point) →∙ (T.L.Layer , T.L.layer-point)
  layer-map = N.pointed-map

  mapping-map = Mapping.pull h M
  cover-map = P.map∙ a

  mapping-action : π a S.Y → π a T.Y
  mapping-action = fst (πHom (suc (suc n)) mapping-map)

  cover-action : π a (P.S.space∙ a) → π a (P.T.space∙ a)
  cover-action = fst (πHom (suc (suc n)) cover-map)

  layer-action : π (suc (suc n)) (S.L.Layer , S.L.layer-point)
    → π (suc (suc n)) (T.L.Layer , T.L.layer-point)
  layer-action = fst (πHom (suc n) layer-map)

  coefficient-action : E.coHom q ℤ/2 A → E.coHom q ℤ/2 B
  coefficient-action = E.coHomFun q h

  abstract
    cover-natural : (x : π a (P.S.space∙ a))
      → Iso.fun (fst T.C.cover-groupIso) (cover-action x)
        ≡ mapping-action (Iso.fun (fst S.C.cover-groupIso) x)
    cover-natural x =
        cong (λ f → f (cover-action x))
          (cong ST.map (cong fst (LES.Ω^fibf→A≡ a T.C.unit)))
      ∙ sym (Fiber.π-compose (suc (suc n)) (P.T.projection a) cover-map x)
      ∙ Fiber.π-compose (suc (suc n)) mapping-map (P.S.projection a) x
      ∙ cong mapping-action
        (sym (funExt⁻ (cong ST.map (cong fst (LES.Ω^fibf→A≡ a S.C.unit))) x))

    inverse-cover-natural : (x : π a S.Y)
      → cover-action (Iso.inv (fst S.C.cover-groupIso) x)
        ≡ Iso.inv (fst T.C.cover-groupIso) (mapping-action x)
    inverse-cover-natural x = isoFunInjective (fst T.C.cover-groupIso) _ _
      (cover-natural (Iso.inv (fst S.C.cover-groupIso) x)
      ∙ cong mapping-action (Iso.sec (fst S.C.cover-groupIso) x)
      ∙ sym (Iso.sec (fst T.C.cover-groupIso) (mapping-action x)))

    inverse-mapping-natural : (x : E.coHom q ℤ/2 A)
      → mapping-action (Iso.inv (fst (S.Coeff.coefficientGroupIso (suc (suc n)) q)) x)
        ≡ Iso.inv (fst (T.Coeff.coefficientGroupIso (suc (suc n)) q)) (coefficient-action x)
    inverse-mapping-natural x = isoFunInjective
      (fst (T.Coeff.coefficientGroupIso (suc (suc n)) q)) _ _
      (Mapping.Natural.coordinates-natural h a q
        (Iso.inv (fst (S.Coeff.coefficientGroupIso (suc (suc n)) q)) x)
      ∙ cong coefficient-action (Iso.sec (fst (S.Coeff.coefficientGroupIso (suc (suc n)) q)) x)
      ∙ sym (Iso.sec (fst (T.Coeff.coefficientGroupIso (suc (suc n)) q)) (coefficient-action x)))

  abstract
    boundary-natural : (x : π a (P.S.space∙ a))
      → layer-action (Iso.fun (fst S.C.boundary-groupIso) x)
        ≡ Iso.fun (fst T.C.boundary-groupIso) (cover-action x)
    boundary-natural = NB.homotopy-boundary-square (suc n)

  abstract
    actual-coefficient-natural : (x : E.coHom q ℤ/2 A)
      → layer-action (Iso.fun (fst S.actual-coefficient) x)
        ≡ Iso.fun (fst T.actual-coefficient) (coefficient-action x)
    actual-coefficient-natural x =
        boundary-natural
          (Iso.inv (fst S.C.cover-groupIso)
            (Iso.inv (fst (S.Coeff.coefficientGroupIso (suc (suc n)) q)) x))
      ∙ cong (Iso.fun (fst T.C.boundary-groupIso))
          (inverse-cover-natural
            (Iso.inv (fst (S.Coeff.coefficientGroupIso (suc (suc n)) q)) x))
      ∙ cong (Iso.fun (fst T.C.boundary-groupIso) ∘ Iso.inv (fst T.C.cover-groupIso))
          (inverse-mapping-natural x)

  abstract
    inverse-coefficient-natural : (x : π (suc (suc n)) (S.L.Layer , S.L.layer-point))
      → Iso.inv (fst T.actual-coefficient) (layer-action x)
        ≡ coefficient-action (Iso.inv (fst S.actual-coefficient) x)
    inverse-coefficient-natural x =
        cong (Iso.inv (fst T.actual-coefficient) ∘ layer-action)
          (sym (Iso.sec (fst S.actual-coefficient) x))
      ∙ cong (Iso.inv (fst T.actual-coefficient))
          (actual-coefficient-natural (Iso.inv (fst S.actual-coefficient) x))
      ∙ Iso.ret (fst T.actual-coefficient)
          (coefficient-action (Iso.inv (fst S.actual-coefficient) x))

  left-map right-map : (S.L.Layer , S.L.layer-point)
    →∙ EM∙ (E.coHomGr q ℤ/2 B) (suc (suc n))
  left-map = ≃∙map NT.layer-to-EM ∘∙ layer-map
  right-map = Normalization.em-map (E.coHomHom q h) n ∘∙ ≃∙map NS.layer-to-EM

  abstract
    normalized-π-natural : (x : π (suc (suc n)) (S.L.Layer , S.L.layer-point))
      → fst (πHom (suc n) left-map) x ≡ fst (πHom (suc n) right-map) x
    normalized-π-natural x = isoFunInjective
      (equivToIso (fst (Normalization.canonical (E.coHomGr q ℤ/2 B) n))) _ _
      (cong (fst (fst (Normalization.canonical (E.coHomGr q ℤ/2 B) n)))
        (Fiber.π-compose (suc n) (≃∙map NT.layer-to-EM) layer-map x)
      ∙ NT.coefficient-normalization (layer-action x)
      ∙ inverse-coefficient-natural x
      ∙ sym (cong (fst (fst (Normalization.canonical (E.coHomGr q ℤ/2 B) n)))
          (Fiber.π-compose (suc n) (Normalization.em-map (E.coHomHom q h) n)
            (≃∙map NS.layer-to-EM) x)
        ∙ Normalization.canonical-natural (E.coHomGr q ℤ/2 A) (E.coHomGr q ℤ/2 B)
            (E.coHomHom q h) n (fst (πHom (suc n) (≃∙map NS.layer-to-EM)) x)
        ∙ cong coefficient-action (NS.coefficient-normalization x)))

  -- The target EM type detects equality of based maps by the actual
  -- π-map.  Precomposition with the specified source layer equivalence
  -- brings the source into the theorem's exact EM model.
  abstract
    layer-natural : left-map ≡ right-map
    layer-natural = →∙Homogeneous≡ (isHomogeneousEM (suc (suc n)))
      (funExt λ x →
        cong (fst left-map) (sym (retEq (fst NS.layer-to-EM) x))
        ∙ cong (λ h → fst h (fst (fst NS.layer-to-EM) x)) on-EM
        ∙ cong (fst right-map) (retEq (fst NS.layer-to-EM) x))
      where
      inverse-source : EM∙ (E.coHomGr q ℤ/2 A) (suc (suc n))
        →∙ (S.L.Layer , S.L.layer-point)
      inverse-source = ≃∙map (invEquiv∙ NS.layer-to-EM)

      on-EM : left-map ∘∙ inverse-source ≡ right-map ∘∙ inverse-source
      on-EM = Faithfulness.At.faithful (E.coHomGr q ℤ/2 A) (E.coHomGr q ℤ/2 B) n
        (left-map ∘∙ inverse-source) (right-map ∘∙ inverse-source)
        (λ x → Fiber.π-compose (suc n) left-map inverse-source x
          ∙ normalized-π-natural (fst (πHom (suc n) inverse-source) x)
          ∙ sym (Fiber.π-compose (suc n) right-map inverse-source x))
