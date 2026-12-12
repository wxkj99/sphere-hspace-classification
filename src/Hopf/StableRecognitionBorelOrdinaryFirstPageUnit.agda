{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelOrdinaryFirstPageUnit where

-- The original adjacent product has a full left-unit law in the three
-- original ordinary FirstPage coordinates.  The target layer carry
-- is exactly the one already used for the pure product theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionFirstPageOrdinary as Ordinary
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelLocalCupUnit as LocalUnit
import Hopf.StableRecognitionBorelActualSectionUnit as Unit
import Hopf.StableRecognitionBorelAdjacentFirstPagePure as Adjacent

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B)) (q : ℕ) where
  private
    module C (b : typ B) = Coefficients.Coefficients (F b) 0 q
    module A = Unit.At (typ B) F q
    module U = LocalUnit.At B F connected q
    module P = Adjacent.At (typ B) F 0 q A.coefficient-unit A.zero-coefficient
    module TC = Trivialization.Trivialize B connected C.C
    module TD = Trivialization.Trivialize B connected C.D

  ordinary-unit : Cohomology.coHom 0 (C.C (pt B)) (typ B)
  ordinary-unit = ST.∣ (λ _ → A.coefficient-unit (pt B)) ∣₂

  module InDegree (n j p : ℕ) where
    private
      degree = Height.height (suc (suc n)) j
      module X = Ordinary.At B F connected n 0 0
      module Y = Ordinary.At B F connected j p q
      module Z = Ordinary.At B F connected (suc degree) p q
      module Product = P.InDegree n j 0 p
      module Actual = A.InDegree n j p

      local-unit : (x : fst (πGr (suc n) X.P.L.ActualLayer))
        → Iso.fun (fst X.actual-first-page) x ≡ ordinary-unit
        → Iso.fun (fst X.P.actual-first-page-group) x ≡ ST.∣ A.coefficient-unit ∣₂
      local-unit x given = isoFunInjective (fst (TC.cohomology 0)) _ _
        (given ∙ sym U.ordinary-unit)

    target-layer-path = Product.target-layer-path
    product = Product.product

    formula : (x : fst (πGr (suc n) X.P.L.ActualLayer)) (y : fst (πGr (suc j) Y.P.L.ActualLayer))
      → Iso.fun (fst X.actual-first-page) x ≡ ordinary-unit
      → Iso.fun (fst Z.actual-first-page) (product x y)
        ≡ Iso.fun (fst Y.actual-first-page) y
    formula x y unit-coordinate = cong (Iso.fun (fst (TD.cohomology p)))
      (Product.target-value (Actual.product x y) ∙ Actual.formula x y (local-unit x unit-coordinate))
