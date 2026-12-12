{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualPageEvaluation where

-- The comparison map uses the ONE actual fixed-offset geometric
-- product family.  This fixes Phi on every finite page without an
-- uninstantiated multiplication parameter.  Differential and quotient
-- compatibility are subsequently proved for exactly these maps.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFinitePageProducts as Products
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module E = Evaluation.At m positive Q k pages
    module P = Products.At (typ B) (Path.At.Fiber B) D k pages

  products : E.Products
  products = P.products

  private
    module Actual = E.WithProducts products

  open Actual public using (evaluate; map; map-bounded; comparison)

  module Cell (p q : ℕ) (total : p + q ≤ guard D) where
    open Actual.Cell p q total public using
      (p-position; q-position; expression-bound; value; map; on-single)
