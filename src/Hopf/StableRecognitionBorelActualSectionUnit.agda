{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualSectionUnit where

-- Full unit formula for the ORIGINAL actual adjacent section relative
-- product.  Reuse the already proved whole coordinate square, then
-- apply the arbitrary-right-class local unit theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroupStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Group.Base using (πGr)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalars
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelActualSectionPure as Actual
import Hopf.StableRecognitionBorelRelativeUnitFormula as Unit

module At (B : Type) (F : B → Type) (q : ℕ) where
  private
    module C (b : B) = Coefficients.Coefficients (F b) 0 q
    module Double = Two.At ℤ/2 Scalars.field-double

  coefficient-unit : (b : B) → Cohomology.coHom 0 ℤ/2 (F b)
  coefficient-unit b = Cup.1ₕ {G'' = ℤ/2Ring}

  zero-coefficient : (b : B) → Cohomology.coHom q ℤ/2 (F b)
  zero-coefficient b = AbGroupStr.0g (snd (C.D b))

  private
    c-two : (b : B) → Two.ExponentTwo (C.C b)
    c-two b = Double.cohomology-double (F b) 0
    d-two : (b : B) → Two.ExponentTwo (C.D b)
    d-two b = Double.cohomology-double (F b) q
    module A = Actual.At B F 0 q coefficient-unit zero-coefficient

  module InDegree (n j p : ℕ) where
    private
      degree = Height.height (suc (suc n)) j
      old = suc (Height.height (suc (suc (n + 0))) (j + p))
      module P = A.InDegree n j 0 p
      module X = Sections.FirstPage B F n 0 0
      module Y = Sections.FirstPage B F j p q
      module Z = Sections.Family B F old q
      module Result = Unit.At.Over B C.C C.D c-two d-two C.tensor-hom
        coefficient-unit (λ b → Cup.1ₕ-⌣ {G'' = ℤ/2Ring} q) n j p P.cast-degree
        X.L.ActualLayer Y.L.ActualLayer Z.ActualLayer
        (≃∙map X.L.layer-to-sections) (≃∙map Y.L.layer-to-sections)
        P.target P.original P.square

    product = P.product
    target-value = P.target-value
    target-carry = P.target-carry

    formula : (x : fst (πGr (suc n) X.L.ActualLayer)) (y : fst (πGr (suc j) Y.L.ActualLayer))
      → Iso.fun (fst X.actual-first-page-group) x ≡ ST.∣ coefficient-unit ∣₂
      → target-value (product x y) ≡ Iso.fun (fst Y.actual-first-page-group) y
    formula = Result.formula
