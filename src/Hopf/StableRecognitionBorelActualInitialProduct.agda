{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualInitialProduct where

-- The original ProductInitial.Pair.Formula for the SAME actual Phi_0.
-- Ordered term evaluation, original base/fibre classOf, both selected
-- cell degree transports and the original coefficient injection are
-- now identified.  The sole recognition input is the permitted
-- previous-stage fibre recognition in q <= Q.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Hopf.StableRecognition using (K; χ; classOf)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelInitialCellPure as CellPure
import Hopf.StableRecognitionBorelInitialBasisClasses as Classes
import Hopf.StableRecognitionBorelMonomialScalarInsertion as Scalar
import Hopf.StableRecognitionBorelActualBasis as ActualBasis
import Hopf.StableRecognitionBorelGeometricInitial as Geometric
import Hopf.StableRecognitionBorelProductInitial as Initial
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

module At (m : ℕ) (positive : 0 < m) (Q : ℕ)
  (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q)) where
  private
    D = suc Q
    module P = Actual.At m positive Q 0 zero-≤
    module V = CellPure.At m positive Q
    module I = Insertion.On (K (suc m)) (K m)
    module Geo = Geometric.At m positive Q recognized
    module Result = Initial.At m positive Q recognized P.products

    collar : ∀ {p q} → p + q ≤ D → p + q ≤ guard D
    collar total = ≤-suc (≤-suc total)

  opaque
    formula : Result.ProductFormula
    formula p q total height b z =
      Geo.ordinary-formula p q (collar total) (Cell.value (Basis.source b z))
      ∙ V.Cell.formula p q (collar total) (Basis.source b z)
      ∙ cong₂ (I.insert p q) (Basis.fiber-class b z) (Basis.base-class b z)
      ∙ sym (Scalar.At.insertion-scalar m positive Q q height (recognized q height)
          (K (suc m)) p z (classOf (ActualBasis.At.AnyDegree.original-monomial m positive Q p b)))
      where
      module Basis = Classes.At.Pair m positive Q p q height
      module Cell = P.Cell p q (collar total)
