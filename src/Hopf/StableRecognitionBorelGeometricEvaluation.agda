{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelGeometricEvaluation where

-- Class formulas for the SAME actual selected-page comparison.  Keep
-- this evaluation layer separate from the pure initial-grid assembly,
-- and refer to its named maps without recopying the entire page module.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Hopf.StableRecognition using (χ; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionBorelInitialGrid as Initial
import Hopf.StableRecognitionBorelInitialComparison as Coefficients
import Hopf.StableRecognitionBorelInitialNormalization as Normalization
import Hopf.StableRecognitionBorelActualBasis as ActualBasis
import Hopf.StableRecognitionBorelGeometricInitial as Geometric

module At (m : ℕ) (positive : 0 < m) (Q : ℕ)
  (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q)) where
  -- These aliases are individual functions, not whole applied modules.
  source = Initial.At.source m positive Q recognized
  map = Geometric.At.map m positive Q recognized
  ordinary = Geometric.At.ordinary m positive Q recognized
  ordinary-map = Geometric.At.ordinary-map m positive Q recognized

  module Cell (p q : ℕ) (total : p + q ≤ guard (suc Q)) (height : q ≤ Q) where
    module C = Coefficients.AnyDegree m positive Q p q height (recognized q height)

    on-pair-classes : (b : C.BottomBasis) (z : Mon m q)
      → fst (LinearIso.forward (ordinary p q total))
          (fst (map p q) (single (C.product-basis b z)))
        ≡ C.coefficient-insertion z (classOf (C.B.V.original-monomial b))
    on-pair-classes b z = ordinary-map p q total _
      ∙ Initial.At.map-bounded m positive Q recognized p q height _ ∙ C.on-pair-classes b z

  module Bottom (p : ℕ) (bound : p ≤ suc Q) where
    module C = Normalization.At m positive Q p (recognized 0 zero-≤)
    module V = ActualBasis.At.Degree m positive Q p bound

    total : p + 0 ≤ guard (suc Q)
    total = subst (_≤ guard (suc Q)) (sym (+-zero p)) (≤-suc (≤-suc bound))

    normalized-value : (v : fst (source p 0))
      → C.N.normalize (fst (LinearIso.forward (ordinary p 0 total)) (fst (map p 0) v)) ≡ V.evaluate v
    normalized-value v = cong C.N.normalize
      (ordinary-map p 0 total v ∙ Initial.At.map-bounded m positive Q recognized p 0 zero-≤ v)
      ∙ C.bottom-normalization v

    triangle : (v : fst (source p 0))
      → C.N.normalize (fst (LinearIso.forward (ordinary p 0 total)) (fst (map p 0) v))
        ≡ χ (suc m) p (Iso.fun V.bottom-sum-iso v)
    triangle v = normalized-value v ∙ V.triangle v

    recognition : isEquiv (fst (map p 0)) → isEquiv (χ (suc m) p)
    recognition proof = V.recognition (subst isEquiv (funExt normalized-value)
      (snd (compEquiv (fst (map p 0) , proof)
        (compEquiv (fst (linear-equivalence (ordinary p 0 total))) (isoToEquiv (fst C.N.normalization))))))
