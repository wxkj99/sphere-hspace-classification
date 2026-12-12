{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelEMUnitAdjoint where

-- A lowest left loop representing the true coefficient unit acts as
-- the IDENTITY on the whole right EM space after the genuine partial
-- decoder.  Full EM-map faithfulness is used before any sections are
-- taken; a finite basis or a spanning statement is not assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Homotopy.Loopspace using (Ω^_)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionWhiteheadNormalization as Composition
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionPointedMappingLoops as Adjoint
import Hopf.StableRecognitionSmashLoopRepresentatives as Representatives
import Hopf.StableRecognitionBorelEMCup as Cup
import Hopf.StableRecognitionBorelEMCupCoordinates as Coordinates
import Hopf.StableRecognitionEMLoopCoefficient as Decoder
import Hopf.StableRecognitionEMLoopNormalization as Normalization
import Hopf.StableRecognitionBorelEMPartialLoopCoordinates as Partial
import Hopf.StableRecognitionEMMapFaithfulness as Faithfulness

module At (C D : AbGroup ℓ-zero)
  (c-two : Two.ExponentTwo C) (d-two : Two.ExponentTwo D)
  (β : AbGroupHom (C ⨂ D) D)
  (unit : fst C) (unit-law : (y : fst D) → fst β (unit ⊗ y) ≡ y)
  (n j : ℕ) where
  private
    module P = Cup.At C D D β n j
    module K = Coordinates.At C D D c-two d-two d-two β n j
    module A = Adjoint.Smash P.X P.Y P.Z P.map
    module R = Representatives.At P.X P.Y P.Z P.map n j
    module L = Partial.At D
    module LN = L.ExponentTwo d-two
    module Right = Normalization.At D d-two j
    module Target = Normalization.At D d-two P.degree
    module Detect = Faithfulness.At D D j

  module WithLoop (p : typ ((Ω^ P.k) P.X))
    (unit-coordinate : Iso.fun (fst K.left-coordinate) ST.∣ p ∣₂ ≡ unit) where

    action : P.Y →∙ P.Y
    action = ≃∙map (L.decode P.k j) ∘∙ fst (A.adjoint P.k) p

    coefficient : (y : fst (πGr (suc j) P.Y))
      → Iso.fun (fst K.right-coordinate) (fst (πHom (suc j) action) y)
        ≡ Iso.fun (fst K.right-coordinate) y
    coefficient y = Right.sphere-to-loop (fst (πHom (suc j) action) y)
      ∙ cong (Iso.fun (fst (Decoder.native D (suc j))))
          (Composition.π-compose (suc j) (≃∙map (L.decode P.k j)) (fst (A.adjoint P.k) p) y)
      ∙ LN.coefficient P.k j (fst (πHom (suc j) (fst (A.adjoint P.k) p)) y)
      ∙ cong (Iso.fun (fst (Decoder.native D (suc P.degree)))) (sym (R.on-first p y))
      ∙ sym (Target.sphere-to-loop (P.product ST.∣ p ∣₂ y))
      ∙ K.formula ST.∣ p ∣₂ y
      ∙ cong (λ c → fst β (c ⊗ Iso.fun (fst K.right-coordinate) y)) unit-coordinate
      ∙ unit-law (Iso.fun (fst K.right-coordinate) y)

    pointed : action ≡ id∙ P.Y
    pointed = Detect.faithful action (id∙ P.Y) λ y →
      isoFunInjective (fst K.right-coordinate) _ _
        (coefficient y ∙ sym (cong (Iso.fun (fst K.right-coordinate))
          (Identity.π-identity (suc j) P.Y y)))
