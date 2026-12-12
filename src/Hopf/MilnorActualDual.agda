{-# OPTIONS --safe #-}
module Hopf.MilnorActualDual where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using (List)
open import Hopf.AdemPresentation using (Op)
open import Hopf.RelationDual using (Dual)
open Dual
open import Hopf.StableRecognitionIndices using (Adm)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.MilnorAdmissibleTargets using (targets)
import Hopf.StableRecognitionActualCoefficients as Actual
import Hopf.MilnorDualCoordinates as Coordinates

-- No coordinate hypothesis remains: these are the actual RP∞
-- coefficient functionals on the Steenrod presentation.
coefficient : ∀ n → List ℕ → Dual n
eval (coefficient n cs) = Actual.coefficient n cs
additivity (coefficient n cs) = Actual.coefficient-add n cs

column : ∀ n → Adm n → Dual n
column n I = coefficient n (targets (I .fst))

module At (n : ℕ) where
  module C = Coordinates.At n (column n)
    (λ I J → Actual.on-admissible n (targets (I .fst)) J)
  open C public using (combination; coordinates; represents; unique)
