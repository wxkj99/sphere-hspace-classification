{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelEMLoopStep where

-- The actual single EM decoding step and the original pi/loop
-- reindexing have the same lowest coefficient for exponent-two
-- groups.  Both complete native decoders are kept, including their
-- Nat transports; their naturality and the actual F2 scalar maps
-- determine the comparison without an orientation assumption.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; compGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; πIso; GrIso-πΩ-π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionWhiteheadNormalization as Composition
import Hopf.StableRecognitionLocalCohomologyNaturality as CoefficientNatural
import Hopf.StableRecognitionPiLoopNaturality as PiNatural
import Hopf.StableRecognitionEMLoopCoefficient as Decoder
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars

module Coordinates (C : AbGroup ℓ-zero) (a : ℕ) where
  Space : Pointed₀
  Space = Ω (EM∙ C (suc (suc a)))

  left right : GroupIso (πGr a Space) (AbGroup→Group C)
  left = compGroupIso
    (GroupEquiv→GroupIso (πIso (Layers.em-step C (suc a)) a)) (Decoder.native C a)
  right = compGroupIso (GrIso-πΩ-π {A = EM∙ C (suc (suc a))} a)
    (Decoder.native C (suc a))

module Natural (C D : AbGroup ℓ-zero) (φ : AbGroupHom C D) (a : ℕ) where
  private
    module S = Coordinates C a
    module T = Coordinates D a
    source-map = CoefficientNatural.em-map φ (suc (suc a))
    target-map = CoefficientNatural.em-map φ (suc a)
    source-step = ≃∙map (Layers.em-step C (suc a))
    target-step = ≃∙map (Layers.em-step D (suc a))

  map : S.Space →∙ T.Space
  map = Ω→ source-map

  private
    step-square : target-step ∘∙ map ≡ target-map ∘∙ source-step
    step-square = →∙Homogeneous≡ (isHomogeneousEM {G = D} (suc a))
      (funExt (CoefficientNatural.decoder-natural φ (suc a)))

  left-value : (x : fst (πGr a S.Space))
    → Iso.fun (fst T.left) (fst (πHom a map) x) ≡ fst φ (Iso.fun (fst S.left) x)
  left-value x = cong (Iso.fun (fst (Decoder.native D a)))
      (sym (Composition.π-compose a target-step map x)
        ∙ cong (λ h → fst (πHom a h) x) step-square
        ∙ Composition.π-compose a target-map source-step x)
    ∙ Decoder.native-natural φ a (fst (πHom a source-step) x)

  right-value : (x : fst (πGr a S.Space))
    → Iso.fun (fst T.right) (fst (πHom a map) x) ≡ fst φ (Iso.fun (fst S.right) x)
  right-value x = cong (Iso.fun (fst (Decoder.native D (suc a))))
      (PiNatural.one a source-map x)
    ∙ Decoder.native-natural φ (suc a)
      (Iso.fun (fst (GrIso-πΩ-π {A = EM∙ C (suc (suc a))} a)) x)

module At (C : AbGroup ℓ-zero) (two : Two.ExponentTwo C) (a : ℕ) where
  private
    module T = Coordinates C a
    module F = Coordinates ℤ/2 a
    module S = Scalars.At C two

    generator : fst (πGr a F.Space)
    generator = Iso.inv (fst F.right) one2

    scalar : fst (πGr a T.Space) → AbGroupHom ℤ/2 C
    scalar x = S.scalar (Iso.fun (fst T.right) x)

    module N (x : fst (πGr a T.Space)) = Natural ℤ/2 C (scalar x) a

    lifted : fst (πGr a T.Space) → fst (πGr a T.Space)
    lifted x = fst (πHom a (N.map x)) generator

    lift-value : (x : fst (πGr a T.Space)) → lifted x ≡ x
    lift-value x = isoFunInjective (fst T.right) _ _
      (N.right-value x generator ∙ cong (fst (scalar x)) (Iso.sec (fst F.right) one2))

  opaque
    formula : (x : fst (πGr a (Ω (EM∙ C (suc (suc a))))))
      → Iso.fun (fst (Decoder.native C a))
          (fst (πHom a (≃∙map (Layers.em-step C (suc a)))) x)
        ≡ Iso.fun (fst (Decoder.native C (suc a)))
          (Iso.fun (fst (GrIso-πΩ-π {A = EM∙ C (suc (suc a))} a)) x)
    formula x = cong (Iso.fun (fst T.left)) (sym (lift-value x))
      ∙ N.left-value x generator
      ∙ cong (fst (scalar x))
          (Scalars.scalar-coordinates-unique F.left F.right generator
            ∙ Iso.sec (fst F.right) one2)
