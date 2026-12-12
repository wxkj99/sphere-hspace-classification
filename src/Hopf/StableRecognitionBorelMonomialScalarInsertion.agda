{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMonomialScalarInsertion where

-- The original finite-basis monomial injection used by Phi_2 is the
-- actual F2 scalar map of its specified classOf.  This identifies the
-- RHS of ProductInitial.Pair.Formula with the pure cup formula.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
open import Hopf.StableRecognition using (K; χ; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Field
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCoefficientMaps as Maps
import Hopf.StableRecognitionBorelFiberInsertion as Fiber

module At (m : ℕ) (positive : 0 < m) (Q q : ℕ) (bound : q ≤ Q)
  (recognized : isEquiv (χ m q)) where
  private
    module F = Fiber.At m positive Q q bound recognized
    module T = Two.At ℤ/2 Field.field-double
    module S = Scalars.At (Cohomology.coHomGr q ℤ/2 (K m))
      (T.cohomology-double (K m) q)

  injection-scalar : (z : Mon m q) → F.injection z ≡ S.scalar (classOf z)
  injection-scalar z = S.scalar-unique (F.injection z)
    ∙ cong S.scalar (F.injection-one z)

  insertion-scalar : (B : Type) (p : ℕ) (z : Mon m q)
    (v : Cohomology.coHom p ℤ/2 B)
    → Maps.At.map B p (F.injection z) v
      ≡ Maps.At.map B p (S.scalar (classOf z)) v
  insertion-scalar B p z v = cong (λ f → Maps.At.map B p f v) (injection-scalar z)
