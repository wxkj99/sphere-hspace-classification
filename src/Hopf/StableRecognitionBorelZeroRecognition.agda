{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelZeroRecognition where

-- The specified chi in degree zero is an equivalence, directly from
-- the empty monomial and connectedness of K_m.  This is independent of
-- all positive-degree recognition and of any spectral sequence.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)
open import Hopf.StableRecognition using (χ)
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionSums using (F₂)
import Hopf.StableRecognitionBorelZeroCoefficients as Zero
import Hopf.StableRecognitionBorelContractibleScalars as Scalar
import Hopf.StableRecognitionBorelFreeGroupExt as Ext
import Hopf.StableRecognitionFiniteFiberCoordinates as Fiber

module At (m : ℕ) (positive : 0 < m) where
  module Z = Zero.At m positive
  module S = Scalar.On (Mon m 0) (Z.unit-monomial , λ z → sym (Z.unique-monomial z))
  module E = Fiber.Evaluation m 0

  scalar-triangle : (v : F₂ (Mon m 0))
    → χ m 0 v ≡ fst Z.unit-hom (fst S.count-hom v)
  scalar-triangle = Ext.on-singles E.hom (compGroupHom S.count-hom Z.unit-hom)
    (λ z → E.on-single z ∙ Z.monomial-unit z
      ∙ sym (cong (fst Z.unit-hom) (S.count-single z)))

  recognition : isEquiv (χ m 0)
  recognition = subst isEquiv (sym (funExt scalar-triangle))
    (isoToIsEquiv (compIso (invIso S.scalar-iso) Z.unit-iso))
