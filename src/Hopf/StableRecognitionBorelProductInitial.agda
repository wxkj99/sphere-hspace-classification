{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelProductInitial where

-- The initial value required of the actual finite-window multiplication
-- is stated on the original base/fibre monomials.  Once that concrete
-- cup formula is supplied, the SAME PageEvaluation comparison inherits
-- the proved finite coefficient coordinates and specified chi triangle.
-- This module does not supply or assume the final recognition theorem.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Hopf.StableRecognition using (χ; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded
import Hopf.StableRecognitionBorelInitialBasis as Basis
import Hopf.StableRecognitionBorelInitialComparison as Coefficients
import Hopf.StableRecognitionBorelInitialNormalization as Normalization
import Hopf.StableRecognitionBorelActualBasis as ActualBasis
import Hopf.StableRecognitionBorelGeometricInitial as Geometric
import Hopf.StableRecognitionBorelGeometricEvaluation as GeometricEvaluation
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelPageExtension as Extension
import Hopf.StableRecognitionBorelInitialAgreement as Agreement

private
  injective-coordinate : {A B : LeftModule Integral.ℤRing ℓ-zero}
    (e : LinearIso A B) (x y : fst A)
    → fst (LinearIso.forward e) x ≡ fst (LinearIso.forward e) y → x ≡ y
  injective-coordinate e x y path = sym (LinearIso.retract e x)
    ∙ cong (fst (LinearIso.backward e)) path ∙ LinearIso.retract e y

module At (m : ℕ) (positive : 0 < m) (Q : ℕ)
  (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q))
  (products : Evaluation.At.Products m positive Q 0 zero-≤) where
  private
    D = suc Q
    module E = Evaluation.At m positive Q 0 zero-≤
    module Phi = E.WithProducts products
    module B = Bounded.Bounded {ℓ = ℓ-zero} Integral.ℤRing
    ordinary = Geometric.At.ordinary m positive Q recognized
    old-map = Geometric.At.map m positive Q recognized

    collar : ∀ {p q} → p + q ≤ D → p + q ≤ guard D
    collar total = ≤-suc (≤-suc total)

  open Phi public using (map; comparison)

  module Pair (p q : ℕ) (total : p + q ≤ D) (height : q ≤ Q) where
    private
      module C = Coefficients.AnyDegree m positive Q p q height (recognized q height)

    -- This is the remaining ACTUAL E2 product identity, expressed in
    -- ordinary cohomology with its actual coefficient insertion.
    Formula : Type
    Formula = (b : C.BottomBasis) (z : Mon m q)
      → fst (LinearIso.forward (ordinary p q (collar total)))
          (Phi.Cell.value p q (collar total) (C.product-basis b z))
        ≡ C.coefficient-insertion z (classOf (C.B.V.original-monomial b))

  ProductFormula : Type
  ProductFormula = (p q : ℕ) (total : p + q ≤ D) (height : q ≤ Q)
    → Pair.Formula p q total height

  module WithInitialProduct (formula : ProductFormula) where
    private
      module C (p q : ℕ) (height : q ≤ Q) =
        Coefficients.AnyDegree m positive Q p q height (recognized q height)

      on-pair : (p q : ℕ) (total : p + q ≤ D) (height : q ≤ Q)
        (b : C.BottomBasis p q height) (z : Mon m q)
        → fst (map p q) (single (C.product-basis p q height b z))
          ≡ fst (old-map p q) (single (C.product-basis p q height b z))
      on-pair p q total height b z = injective-coordinate
        (ordinary p q (collar total)) _ _
        (cong (fst (LinearIso.forward (ordinary p q (collar total))))
          (cong (λ f → fst f (single (C.product-basis p q height b z)))
            (Phi.map-bounded p q (collar total))
            ∙ Phi.Cell.on-single p q (collar total) (C.product-basis p q height b z))
          ∙ formula p q total height b z
          ∙ sym (GeometricEvaluation.At.Cell.on-pair-classes m positive Q recognized
            p q (collar total) height b z))

      on-basis : (p q : ℕ) (total : p + q ≤ D) (height : q ≤ Q)
        (b : C.SourceBasis p q height)
        → fst (map p q) (single b) ≡ fst (old-map p q) (single b)
      on-basis p q total height b =
        cong (λ v → fst (map p q) (single v)) (sym (Iso.ret e b))
        ∙ on-pair p q total height (fst (Iso.fun e b)) (snd (Iso.fun e b))
        ∙ cong (λ v → fst (old-map p q) (single v)) (Iso.ret e b)
        where
        e = Basis.At.initial-basis-iso m positive Q p q height

    agrees : (p q : ℕ) (total : p + q ≤ D) (height : q ≤ Q)
      (v : fst (Geometric.At.I.source m positive Q recognized p q))
      → fst (map p q) v ≡ fst (old-map p q) v
    agrees p q total height = Extension.linear-ext (map p q) (old-map p q)
      (on-basis p q total height)

    private
      module Transfer = Agreement.Over.At Integral.ℤRing D (suc-≤-suc zero-≤)
        (Geometric.At.comparison m positive Q recognized)
        (Geometric.At.initial-coordinates m positive Q recognized)
        (Geometric.At.zero-equivalence m positive Q recognized)
        map (λ p q total height → agrees p q total (pred-≤-pred height))

    initial-coordinates : B.InitialCoordinates D comparison
    initial-coordinates = Transfer.initial-coordinates

    zero-equivalence : isEquiv (fst (map 0 0))
    zero-equivalence = Transfer.zero-equivalence

    module Bottom (p : ℕ) (bound : p ≤ D) where
      private
        module N = Normalization.At m positive Q p (recognized 0 zero-≤)
        module V = ActualBasis.At.Degree m positive Q p bound
        total : p + 0 ≤ D
        total = subst (_≤ D) (sym (+-zero p)) bound

      triangle : (v : fst (Geometric.At.I.source m positive Q recognized p 0))
        → N.N.normalize (fst (LinearIso.forward (ordinary p 0 (collar total))) (fst (map p 0) v))
          ≡ χ (suc m) p (Iso.fun V.bottom-sum-iso v)
      triangle v = cong (λ z → N.N.normalize
        (fst (LinearIso.forward (ordinary p 0 (collar total))) z))
        (agrees p 0 total zero-≤ v)
        ∙ GeometricEvaluation.At.Bottom.triangle m positive Q recognized p bound v

      recognition : isEquiv (fst (map p 0)) → isEquiv (χ (suc m) p)
      recognition given = GeometricEvaluation.At.Bottom.recognition m positive Q recognized p bound
        (subst isEquiv (funExt (agrees p 0 total zero-≤)) given)
