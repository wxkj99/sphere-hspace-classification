{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerCupCoordinates where

-- The constructed coefficient-cup candidate on actual adjacent
-- layers has the specified cup value on every lowest pi class.
-- The input coordinates are the original LES/cover coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (GroupEquiv→GroupIso; invGroupIso; compGroupIso)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; πIso)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelEMCup as EM
import Hopf.StableRecognitionBorelEMCupCoordinates as Coordinate
import Hopf.StableRecognitionBorelLayerCup as Cup
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelSmashProductTransfer as Transfer

module At (A : Type) (n j q r : ℕ) where
  private
    module C = Coefficient.Coefficients A q r
    module L = Layers.At A n j q r
    module U = Cup.At A n j q r
    module E = EM.At C.C C.D C.E C.tensor-hom n j
    module K = Coordinate.Coefficients A q r n j
    module T = Transfer.At C.C C.D C.E n j L.X L.Y (Ω L.Target)
      L.left-coordinate L.right-coordinate L.target-coordinate
    module P = Pairing.At L.X L.Y (Ω L.Target) U.candidate n j
    module NX = Normalization.MappingLayer A n q
    module NY = Normalization.MappingLayer A j r

    left-pi : GroupIso (πGr (suc n) E.X) (πGr (suc n) L.X)
    left-pi = GroupEquiv→GroupIso (πIso L.left-coordinate (suc n))

    right-pi : GroupIso (πGr (suc j) E.Y) (πGr (suc j) L.Y)
    right-pi = GroupEquiv→GroupIso (πIso L.right-coordinate (suc j))

  left-coordinate : GroupIso (πGr (suc n) L.X) (AbGroup→Group C.C)
  left-coordinate = compGroupIso (invGroupIso left-pi) K.left-coordinate

  right-coordinate : GroupIso (πGr (suc j) L.Y) (AbGroup→Group C.D)
  right-coordinate = compGroupIso (invGroupIso right-pi) K.right-coordinate

  target-coordinate : GroupIso (πGr (suc E.degree) (Ω L.Target)) (AbGroup→Group C.E)
  target-coordinate = compGroupIso
    (GroupEquiv→GroupIso (πIso L.target-coordinate (suc E.degree))) K.target-coordinate

  private
    same-standard : U.standard ≡ E.map
    same-standard = refl

    lifted-formula : (x : fst (πGr (suc n) E.X)) (y : fst (πGr (suc j) E.Y))
      → Iso.fun (fst target-coordinate)
          (P.product (Iso.fun (fst left-pi) x) (Iso.fun (fst right-pi) y))
        ≡ C.cup (Iso.fun (fst K.left-coordinate) x) (Iso.fun (fst K.right-coordinate) y)
    lifted-formula x y =
        cong (Iso.fun (fst K.target-coordinate)) (sym (T.conjugate-product U.candidate x y))
      ∙ cong (λ μ → Iso.fun (fst K.target-coordinate)
          (Pairing.At.product E.X E.Y E.Z μ n j x y))
          (U.selected-coordinate ∙ same-standard)
      ∙ K.formula x y

  opaque
    formula : (x : fst (πGr (suc n) L.X)) (y : fst (πGr (suc j) L.Y))
      → Iso.fun (fst target-coordinate) (P.product x y)
        ≡ C.cup (Iso.fun (fst left-coordinate) x) (Iso.fun (fst right-coordinate) y)
    formula x y =
        cong (Iso.fun (fst target-coordinate))
          (sym (cong₂ P.product (Iso.sec (fst left-pi) x) (Iso.sec (fst right-pi) y)))
      ∙ lifted-formula (Iso.inv (fst left-pi) x) (Iso.inv (fst right-pi) y)

  private
    left-ret : (x : fst (πGr (suc n) L.X))
      → Iso.fun (fst left-pi) (fst (πHom (suc n) (≃∙map NX.layer-to-EM)) x) ≡ x
    left-ret x = sym (Normalization.π-compose (suc n)
        (≃∙map L.left-coordinate) (≃∙map NX.layer-to-EM) x)
      ∙ cong (λ f → fst (πHom (suc n) f) x) (fst (≃∙→ret/sec∙ NX.layer-to-EM))
      ∙ Identity.π-identity (suc n) L.X x

    right-ret : (y : fst (πGr (suc j) L.Y))
      → Iso.fun (fst right-pi) (fst (πHom (suc j) (≃∙map NY.layer-to-EM)) y) ≡ y
    right-ret y = sym (Normalization.π-compose (suc j)
        (≃∙map L.right-coordinate) (≃∙map NY.layer-to-EM) y)
      ∙ cong (λ f → fst (πHom (suc j) f) y) (fst (≃∙→ret/sec∙ NY.layer-to-EM))
      ∙ Identity.π-identity (suc j) L.Y y

  opaque
    actual-left : (x : fst (πGr (suc n) L.X))
      → Iso.fun (fst left-coordinate) x ≡ Iso.inv (fst NX.C.actual-coefficient) x
    actual-left x = cong (Iso.fun (fst K.left-coordinate))
        (isoFunInjective (fst left-pi) _ _ (Iso.sec (fst left-pi) x ∙ sym (left-ret x)))
      ∙ NX.coefficient-normalization x

    actual-right : (y : fst (πGr (suc j) L.Y))
      → Iso.fun (fst right-coordinate) y ≡ Iso.inv (fst NY.C.actual-coefficient) y
    actual-right y = cong (Iso.fun (fst K.right-coordinate))
        (isoFunInjective (fst right-pi) _ _ (Iso.sec (fst right-pi) y ∙ sym (right-ret y)))
      ∙ NY.coefficient-normalization y

    actual-formula : (x : fst (πGr (suc n) L.X)) (y : fst (πGr (suc j) L.Y))
      → Iso.fun (fst target-coordinate) (P.product x y)
        ≡ C.cup (Iso.inv (fst NX.C.actual-coefficient) x)
          (Iso.inv (fst NY.C.actual-coefficient) y)
    actual-formula x y = formula x y ∙ cong₂ C.cup (actual-left x) (actual-right y)
