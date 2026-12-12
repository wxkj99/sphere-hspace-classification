{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialNormalization where

-- The actual comparison on q=0, normalized through the constant-unit
-- H^0 coefficient isomorphism, is exactly the specified Y/chi evaluation.
-- General initial coefficients consequently have pointwise coordinates
-- in the ACTUAL q=0 target, as required by bounded reverse comparison.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin)
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using
  (compGroupHom; GroupIso→GroupHom)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognition using (K; χ)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
import Hopf.StableRecognitionBorelInitialComparison as Initial
import Hopf.StableRecognitionBorelZeroCoefficients as Zero
import Hopf.StableRecognitionBorelFreeGroupExt as FreeExt

module At (m : ℕ) (positive : 0 < m) (Q p : ℕ)
  (recognized-zero : isEquiv (χ m 0)) where
  module Z = Zero.At m positive
  module U = Z.Insertion Q zero-≤ recognized-zero
  module N = Z.Over (K (suc m)) p
  module C₀ = Initial.AnyDegree m positive Q p 0 zero-≤ recognized-zero

  private
    Base = K (suc m)
    left-hom : AbGroupHom (freeGroup C₀.BottomBasis) (E.coHomGr p ℤ/2 Base)
    left-hom = compGroupHom C₀.comparison-hom (GroupIso→GroupHom N.normalization)

    on-basis : (b : C₀.BottomBasis)
      → N.normalize (C₀.comparison (single b)) ≡ C₀.B.V.evaluate (single b)
    on-basis b = cong N.normalize (C₀.on-initial-basis b)
      ∙ cong (λ f → N.normalize (C₀.C.map f
          (C₀.B.V.evaluate (single (fst (Iso.fun (C₀.I.I.initial-basis-iso p 0 zero-≤) b))))))
          (U.injection-unit (snd (Iso.fun (C₀.I.I.initial-basis-iso p 0 zero-≤) b)))
      ∙ N.normalize-unit
          (C₀.B.V.evaluate (single (fst (Iso.fun (C₀.I.I.initial-basis-iso p 0 zero-≤) b))))
      ∙ cong (λ a → C₀.B.V.evaluate (single a)) (C₀.I.I.zero-base-coordinate p zero-≤ b)

  bottom-normalization : (v : F₂ C₀.BottomBasis)
    → N.normalize (C₀.comparison v) ≡ C₀.B.V.evaluate v
  bottom-normalization = FreeExt.on-singles left-hom C₀.B.hom on-basis

  module Degree (q : ℕ) (bound : q ≤ Q) (recognized : isEquiv (χ m q)) where
    module C = Initial.AnyDegree m positive Q p q bound recognized

    private
      n = C.F.C.number
      ZeroTarget = E.coHom p (E.coHomGr 0 ℤ/2 (K m)) Base
      ScalarTarget = E.coHom p ℤ/2 Base

      pointwise-normalization : Iso (Fin n → ZeroTarget) (Fin n → ScalarTarget)
      Iso.fun pointwise-normalization f i = N.normalize (f i)
      Iso.inv pointwise-normalization f i = Iso.inv (fst N.normalization) (f i)
      Iso.sec pointwise-normalization f = funExt λ i → Iso.sec (fst N.normalization) (f i)
      Iso.ret pointwise-normalization f = funExt λ i → Iso.ret (fst N.normalization) (f i)

    target-bottom-iso : Iso (E.coHom p (E.coHomGr q ℤ/2 (K m)) Base) (Fin n → ZeroTarget)
    target-bottom-iso = compIso (fst C.target-group-iso) (invIso pointwise-normalization)

    target-bottom-coordinates : E.coHom p (E.coHomGr q ℤ/2 (K m)) Base ≃ (Fin n → ZeroTarget)
    target-bottom-coordinates = isoToEquiv target-bottom-iso

    -- Orientation and target are exactly those of InitialCoordinates.
    comparison-formula : (v : F₂ C.SourceBasis)
      → (λ i → C₀.comparison (fst C.Source.coordinates v i))
        ≡ fst target-bottom-coordinates (C.comparison v)
    comparison-formula v = funExt λ i → sym
      (cong (Iso.inv (fst N.normalization))
        (funExt⁻ (C.comparison-coordinates v) i
          ∙ sym (bottom-normalization (fst C.Source.coordinates v i)))
        ∙ Iso.ret (fst N.normalization) (C₀.comparison (fst C.Source.coordinates v i)))
