{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialComparison where

-- Actual E2 comparison into H^p(base; H^q(fibre)), conditional only on
-- the previous-stage fibre recognition in q <= Q.  The definition uses
-- the specified finite coordinates; the theorem on-pair-classes proves
-- it is the genuine EM-induced coefficient insertion of each fibre
-- class, applied to the actual base/Y class.  FinData and bounded-Nat
-- Fin indices are explicitly related throughout.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Fin using (Fin)
import Cubical.Data.FinData as FD
import Cubical.Data.SumFin as SF
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Pi using (ΠAbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; compGroupIso; invGroupIso; GroupIso→GroupHom)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognition using (K; χ; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
import Hopf.StableRecognitionBorelInitialCoordinates as Initial
import Hopf.StableRecognitionBorelBottomEvaluation as Bottom
import Hopf.StableRecognitionBorelFiberInsertion as Fiber
import Hopf.StableRecognitionBorelCoefficientMaps as Coefficient
import Hopf.StableRecognitionFreeFiniteCoordinates as Free

module AnyDegree (m : ℕ) (positive : 0 < m) (Q p q : ℕ)
  (fiber-bound : q ≤ Q)
  (recognized : isEquiv (χ m q)) where
  module B = Bottom.AnyDegree m positive Q p
  module F = Fiber.At m positive Q q fiber-bound recognized
  module I = Initial.At m positive Q

  private
    Base = K (suc m)
    FiberGroup = E.coHomGr q ℤ/2 (K m)
    BaseGroup = E.coHomGr p ℤ/2 Base
    N = F.C.number
    enumeration = snd (F.C.F.finite-monomials q fiber-bound)

  module Source = I.WithEnumeration p q fiber-bound N enumeration
  module Target = F.C.Over Base p
  module C = Coefficient.At Base p

  SourceBasis = Source.SourceBasis
  BottomBasis = B.A.BottomBasis p

  target-index-iso : Iso (FD.Fin N) (Fin N)
  target-index-iso = compIso SF.FinDataSumFinIso (equivToIso (SF.SumFin≃Fin N))

  fd-index : Fin N → FD.Fin N
  fd-index = Iso.inv target-index-iso

  sf-index-triangle : (i : Fin N) → SF.FinData→SumFin (fd-index i) ≡ SF.Fin→SumFin i
  sf-index-triangle i = Iso.sec SF.FinDataSumFinIso (SF.Fin→SumFin i)

  private
    SourceMatrix = ΠAbGroup (λ (_ : Fin N) → freeGroup BottomBasis)
    TargetMatrix = ΠAbGroup (λ (_ : Fin N) → BaseGroup)

    target-reindex : AbGroupIso (ΠAbGroup (λ (_ : FD.Fin N) → BaseGroup)) TargetMatrix
    fst target-reindex = domIso target-index-iso
    snd target-reindex = makeIsGroupHom (λ f g → funExt λ i → refl)

  target-group-iso : AbGroupIso (E.coHomGr p FiberGroup Base) TargetMatrix
  target-group-iso = compGroupIso Target.coordinateGroupIso target-reindex

  target-coordinates : E.coHom p FiberGroup Base → Fin N → E.coHom p ℤ/2 Base
  target-coordinates = Iso.fun (fst target-group-iso)

  target-coordinate-formula : ∀ v i → target-coordinates v i ≡ Target.coordinates v (fd-index i)
  target-coordinate-formula v i = refl

  private
    source-hom : AbGroupHom (freeGroup SourceBasis) SourceMatrix
    fst source-hom = fst Source.coordinates
    snd source-hom = makeIsGroupHom Source.coordinate-add

    matrix-hom : AbGroupHom SourceMatrix TargetMatrix
    fst matrix-hom v i = B.V.evaluate (v i)
    snd matrix-hom = makeIsGroupHom (λ u v → funExt λ i → B.add (u i) (v i))

  comparison-hom : AbGroupHom (freeGroup SourceBasis) (E.coHomGr p FiberGroup Base)
  comparison-hom = compGroupHom (compGroupHom source-hom matrix-hom)
    (GroupIso→GroupHom (invGroupIso target-group-iso))

  comparison : F₂ SourceBasis → E.coHom p FiberGroup Base
  comparison = fst comparison-hom

  comparison-coordinates : (v : F₂ SourceBasis)
    → target-coordinates (comparison v) ≡ (λ i → B.V.evaluate (fst Source.coordinates v i))
  comparison-coordinates v = Iso.sec (fst target-group-iso) (λ i → B.V.evaluate (fst Source.coordinates v i))

  product-basis : BottomBasis → Mon m q → SourceBasis
  product-basis b z = Iso.inv (I.I.initial-basis-iso p q fiber-bound) (b , z)

  source-on-pair : (b : BottomBasis) (z : Mon m q) (i : Fin N)
    → fst Source.coordinates (single (product-basis b z)) i
      ≡ Free.select (F.delta z (fd-index i)) (single b)
  source-on-pair b z i = cong (run (Source.C.nat-coordinate i))
    (Source.R.forward-basis (product-basis b z)
      ∙ cong single (Iso.sec (I.I.initial-basis-iso p q fiber-bound) (b , z)))
    ∙ Source.C.coordinate-single b z (SF.Fin→SumFin i)
    ∙ cong (λ j → Free.select (Free.delta (fst enumeration z) j) (single b)) (sym (sf-index-triangle i))

  select-class : Bool → E.coHom p ℤ/2 Base → E.coHom p ℤ/2 Base
  select-class false x = E.0ₕ p
  select-class true x = x

  private
    bottom-select : (b : Bool) (v : F₂ BottomBasis)
      → B.V.evaluate (Free.select b v) ≡ select-class b (B.V.evaluate v)
    bottom-select false v = IsGroupHom.pres1 (snd B.hom)
    bottom-select true v = refl

    selector-action : (b : Bool) (v : E.coHom p ℤ/2 Base)
      → C.map (Fiber.selector b) v ≡ select-class b v
    selector-action false v = C.zero v
    selector-action true v = C.identity v

  coefficient-insertion : Mon m q → E.coHom p ℤ/2 Base → E.coHom p FiberGroup Base
  coefficient-insertion z = C.map (F.injection z)

  insertion-coordinates : (z : Mon m q) (v : E.coHom p ℤ/2 Base) (i : Fin N)
    → target-coordinates (coefficient-insertion z v) i ≡ select-class (F.delta z (fd-index i)) v
  insertion-coordinates z v i = sym (C.composition (F.injection z) (Target.projection (fd-index i)) v)
    ∙ cong (λ f → C.map f v)
      (cong (compGroupHom (F.injection z)) (F.ordinary-projection Base p (fd-index i))
        ∙ F.projection-injection z (fd-index i))
    ∙ selector-action (F.delta z (fd-index i)) v

  on-pair : (b : BottomBasis) (z : Mon m q)
    → comparison (single (product-basis b z)) ≡ coefficient-insertion z (B.V.evaluate (single b))
  on-pair b z = isoFunInjective (fst target-group-iso) _ _ (funExt λ i →
    funExt⁻ (comparison-coordinates (single (product-basis b z))) i
      ∙ cong B.V.evaluate (source-on-pair b z i)
      ∙ bottom-select (F.delta z (fd-index i)) (single b)
      ∙ sym (insertion-coordinates z (B.V.evaluate (single b)) i))

  on-pair-classes : (b : BottomBasis) (z : Mon m q)
    → comparison (single (product-basis b z))
      ≡ coefficient-insertion z (classOf (B.V.original-monomial b))
  on-pair-classes b z = on-pair b z ∙ cong (coefficient-insertion z) (B.on-single b)

  on-initial-basis : (v : SourceBasis)
    → comparison (single v)
      ≡ coefficient-insertion (snd (Iso.fun (I.I.initial-basis-iso p q fiber-bound) v))
        (B.V.evaluate (single (fst (Iso.fun (I.I.initial-basis-iso p q fiber-bound) v))))
  on-initial-basis v = cong (λ b → comparison (single b))
    (sym (Iso.ret (I.I.initial-basis-iso p q fiber-bound) v))
    ∙ on-pair (fst (Iso.fun (I.I.initial-basis-iso p q fiber-bound) v))
      (snd (Iso.fun (I.I.initial-basis-iso p q fiber-bound) v))

-- Retain the bounded interface for callers that already carry p <= D.
-- The actual comparison above is defined without that hypothesis.
module At (m : ℕ) (positive : 0 < m) (Q p q : ℕ)
  (base-bound : p ≤ suc Q) (fiber-bound : q ≤ Q)
  (recognized : isEquiv (χ m q)) where
  open AnyDegree m positive Q p q fiber-bound recognized public

  bounded-on-pair-classes : (b : BottomBasis) (z : Mon m q)
    → comparison (single (product-basis b z))
      ≡ coefficient-insertion z (classOf (Iso.fun (B.A.bottom-basis-iso p base-bound) b))
  bounded-on-pair-classes = on-pair-classes
