{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelEMCupCoordinates where

-- The actual EM coefficient cup has the specified bilinear value on
-- ALL lowest homotopy classes, in the exact sphere-evaluation
-- coordinates used to normalize the geometric Whitehead layers.
-- Each coefficient is reached by its actual F2 scalar homomorphism;
-- no basis, finiteness, or generation theorem is used.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Output
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelCupScalarNaturality as ScalarCup
import Hopf.StableRecognitionBorelEMCup as Cup
import Hopf.StableRecognitionBorelF2CupCoordinates as Field

module At (C D E : AbGroup ℓ-zero)
  (c-two : Two.ExponentTwo C) (d-two : Two.ExponentTwo D) (e-two : Two.ExponentTwo E)
  (β : AbGroupHom (C ⨂ D) E) (n j : ℕ) where
  private
    module T = Cup.At C D E β n j
    module S = Cup.At ℤ/2 ℤ/2 ℤ/2 ScalarCup.field-tensor n j
    module F = Field.At n j

  left-coordinate : GroupIso (πGr (suc n) T.X) (AbGroup→Group C)
  left-coordinate = GroupEquiv→GroupIso (Normalization.canonical C n)

  right-coordinate : GroupIso (πGr (suc j) T.Y) (AbGroup→Group D)
  right-coordinate = GroupEquiv→GroupIso (Normalization.canonical D j)

  target-coordinate : GroupIso (πGr (suc T.degree) T.Z) (AbGroup→Group E)
  target-coordinate = GroupEquiv→GroupIso (Normalization.canonical E T.degree)

  private
    module Scalar (c : fst C) (d : fst D) where
      module A = ScalarCup.At C D E c-two d-two e-two β c d
      module N = Cup.Natural ℤ/2 ℤ/2 ℤ/2 C D E ScalarCup.field-tensor β
        A.left A.right A.target A.tensor-square n j

      left-map = Coefficient.em-map A.left S.k
      right-map = Coefficient.em-map A.right S.l
      target-map = Coefficient.em-map A.target (suc (suc S.degree))
      first = T.map ∘∙ (left-map ⋀→∙ id∙ T.Y)
      crossed = first ∘∙ (id∙ S.X ⋀→∙ right-map)
      homogeneous : isHomogeneous T.Z
      homogeneous = isHomogeneousEM {G = E} (suc (suc T.degree))

      module N₁ = Input.First.InDegree S.X T.X T.Y T.Z left-map T.map homogeneous n j
      module N₂ = Input.Second.InDegree S.X S.Y T.Y T.Z right-map first homogeneous n j
      module N₃ = Output.At.InDegree S.X S.Y S.Z T.Z S.map target-map homogeneous n j

      assemble : crossed ≡ T.map ∘∙ (left-map ⋀→∙ right-map)
      assemble = ⋀→∙Homogeneous≡ homogeneous (λ _ _ → refl)

      comparison : crossed ≡ target-map ∘∙ S.map
      comparison = assemble ∙ sym N.pointed

      product-image : (x : fst (πGr (suc n) S.X)) (y : fst (πGr (suc j) S.Y))
        → fst (πHom (suc S.degree) target-map) (S.product x y)
          ≡ T.product (fst (πHom (suc n) left-map) x) (fst (πHom (suc j) right-map) y)
      product-image x y = sym (N₃.product x y)
        ∙ cong (λ h → Pairing.At.product S.X S.Y T.Z h n j x y) (sym comparison)
        ∙ N₂.product x y ∙ N₁.product x (fst (πHom (suc j) right-map) y)

      left-value : Iso.fun (fst left-coordinate)
        (fst (πHom (suc n) left-map) F.left-one) ≡ c
      left-value = Normalization.canonical-natural ℤ/2 C A.left n F.left-one
        ∙ cong (fst A.left) (Iso.sec (fst F.left-coordinate) one2)

      right-value : Iso.fun (fst right-coordinate)
        (fst (πHom (suc j) right-map) F.right-one) ≡ d
      right-value = Normalization.canonical-natural ℤ/2 D A.right j F.right-one
        ∙ cong (fst A.right) (Iso.sec (fst F.right-coordinate) one2)

  opaque
    formula : (x : fst (πGr (suc n) T.X)) (y : fst (πGr (suc j) T.Y))
      → Iso.fun (fst target-coordinate) (T.product x y)
        ≡ fst β (Iso.fun (fst left-coordinate) x ⊗ Iso.fun (fst right-coordinate) y)
    formula x y =
        cong (Iso.fun (fst target-coordinate)) (sym (cong₂ T.product left-lift right-lift))
      ∙ cong (Iso.fun (fst target-coordinate)) (sym (A.product-image F.left-one F.right-one))
      ∙ Normalization.canonical-natural ℤ/2 E A.A.target T.degree (S.product F.left-one F.right-one)
      ∙ cong (fst A.A.target) F.one-product
      where
      c : fst C
      c = Iso.fun (fst left-coordinate) x
      d : fst D
      d = Iso.fun (fst right-coordinate) y
      module A = Scalar c d

      left-lift : fst (πHom (suc n) A.left-map) F.left-one ≡ x
      left-lift = isoFunInjective (fst left-coordinate) _ _ A.left-value

      right-lift : fst (πHom (suc j) A.right-map) F.right-one ≡ y
      right-lift = isoFunInjective (fst right-coordinate) _ _ A.right-value

module Coefficients (A : Type) (q r n j : ℕ) where
  private
    module C = Coefficient.Coefficients A q r
    module T = Two.At ℤ/2 ScalarCup.field-double
  module Actual = At C.C C.D C.E
    (T.cohomology-double A q) (T.cohomology-double A r) (T.cohomology-double A (q +' r))
    C.tensor-hom n j
  open Actual public using (left-coordinate; right-coordinate; target-coordinate; formula)
