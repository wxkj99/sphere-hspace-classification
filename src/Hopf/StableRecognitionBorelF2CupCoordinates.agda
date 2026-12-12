{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelF2CupCoordinates where

-- Normalize the ACTUAL lowest F2 cup product in the already specified
-- sphere-evaluation coordinates.  Nonzero detection forces the value
-- to be the named scalar 1; no orientation automorphism is discarded.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
open import Cubical.Relation.Nullary using (¬_)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso)
open import Cubical.Homotopy.Group.Base using (πGr; πIso)
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCupScalarNaturality as ScalarCup
import Hopf.StableRecognitionBorelEMCup as Cup
import Hopf.StableRecognitionBorelF2ProductNonzero as Nonzero

private
  inverse-one-nonzero : {G : Group ℓ-zero} (e : GroupIso G (AbGroup→Group ℤ/2))
    → ¬ (Iso.inv (fst e) one2 ≡ GroupStr.1g (snd G))
  inverse-one-nonzero e p = Scalars.one-nonzero
    (sym (Iso.sec (fst e) one2) ∙ cong (Iso.fun (fst e)) p ∙ IsGroupHom.pres1 (snd e))

module At (n j : ℕ) where
  private
    module C = Cup.At ℤ/2 ℤ/2 ℤ/2 ScalarCup.field-tensor n j

  left-coordinate : GroupIso (πGr (suc n) C.X) (AbGroup→Group ℤ/2)
  left-coordinate = GroupEquiv→GroupIso (Normalization.canonical ℤ/2 n)

  right-coordinate : GroupIso (πGr (suc j) C.Y) (AbGroup→Group ℤ/2)
  right-coordinate = GroupEquiv→GroupIso (Normalization.canonical ℤ/2 j)

  target-coordinate : GroupIso (πGr (suc C.degree) C.Z) (AbGroup→Group ℤ/2)
  target-coordinate = GroupEquiv→GroupIso (Normalization.canonical ℤ/2 C.degree)

  left-one : fst (πGr (suc n) C.X)
  left-one = Iso.inv (fst left-coordinate) one2

  right-one : fst (πGr (suc j) C.Y)
  right-one = Iso.inv (fst right-coordinate) one2

  private
    degree-coordinate : GroupIso (πGr (suc C.degree) C.NativeZ) (πGr (suc C.degree) C.Z)
    degree-coordinate = GroupEquiv→GroupIso (πIso C.target-coordinate (suc C.degree))

    product-nonzero : ¬ (C.product left-one right-one ≡ GroupStr.1g (snd (πGr (suc C.degree) C.Z)))
    product-nonzero p = Nonzero.Standard.nonzero n j left-one right-one
      (inverse-one-nonzero left-coordinate) (inverse-one-nonzero right-coordinate)
      (isoFunInjective (fst degree-coordinate) _ _
        (sym (C.post-product left-one right-one) ∙ p
         ∙ sym (IsGroupHom.pres1 (snd degree-coordinate))))

  opaque
    one-product : Iso.fun (fst target-coordinate) (C.product left-one right-one) ≡ one2
    one-product = Scalars.nonzero-one (Iso.fun (fst target-coordinate) (C.product left-one right-one))
      (λ p → product-nonzero (isoFunInjective (fst target-coordinate) _ _
        (p ∙ sym (IsGroupHom.pres1 (snd target-coordinate)))))
