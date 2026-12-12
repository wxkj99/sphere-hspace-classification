{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingLayerLoop where

-- The specified EM coordinate on the LOOP of an actual adjacent
-- layer is the original layer coefficient after the original
-- GrIso-piOmega-pi.  This also computes the looped basic connector.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; compGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; πIso; GrIso-πΩ-π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionEMLoopCoefficient as Decoder
import Hopf.StableRecognitionEMLoopNormalization as Normal
import Hopf.StableRecognitionPiLoopNaturality as PiNatural
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCupScalarNaturality as Field
import Hopf.StableRecognitionBorelEMLoopStep as Step
import Hopf.StableRecognitionBorelMappingLayerConnect as Connect

module At (A : Type) (n q : ℕ) where
  private
    C = Cohomology.coHomGr q ℤ/2 A
    module N = Normalization.MappingLayer A (suc n) q
    module K = Connect.At A (suc n) q
    module F = Two.At ℤ/2 Field.field-double
    two = F.cohomology-double A q
    module Native = Normal.At C two n
    module Single = Step.At C two (suc n)
    module LayerNormal = Normal.Mapping A (suc n) q

  Layer Lower : Pointed₀
  Layer = K.Layer
  Lower = K.Lower

  coordinate : Ω Layer ≃∙ EM∙ C (suc (suc n))
  coordinate = compEquiv∙ (Ω≃∙ N.layer-to-EM) (Layers.em-step C (suc (suc n)))

  coefficient : GroupIso (πGr (suc n) (Ω Layer)) (AbGroup→Group C)
  coefficient = compGroupIso (GroupEquiv→GroupIso (πIso coordinate (suc n)))
    (GroupEquiv→GroupIso (Normalization.canonical C n))

  opaque
    formula : (x : fst (πGr (suc n) (Ω Layer)))
      → Iso.fun (fst coefficient) x
        ≡ Iso.inv (fst N.C.actual-coefficient)
          (Iso.fun (fst (GrIso-πΩ-π {A = Layer} (suc n))) x)
    formula x = cong (fst (fst (Normalization.canonical C n)))
        (Normalization.π-compose (suc n) (≃∙map (Layers.em-step C (suc (suc n))))
          (Ω→ (≃∙map N.layer-to-EM)) x)
      ∙ Native.sphere-to-loop
          (fst (πHom (suc n) (≃∙map (Layers.em-step C (suc (suc n)))))
            (fst (πHom (suc n) (Ω→ (≃∙map N.layer-to-EM))) x))
      ∙ Single.formula (fst (πHom (suc n) (Ω→ (≃∙map N.layer-to-EM))) x)
      ∙ cong (Iso.fun (fst (Decoder.native C (suc (suc n)))))
          (PiNatural.one (suc n) (≃∙map N.layer-to-EM) x)
      ∙ LayerNormal.standard-normalization
          (Iso.fun (fst (GrIso-πΩ-π {A = Layer} (suc n))) x)

  connect : Ω (Ω Lower) →∙ Ω Layer
  connect = Ω→ K.connect

  opaque
    connect-formula : (x : fst (πGr (suc n) (Ω (Ω Lower))))
      → Iso.fun (fst coefficient) (fst (πHom (suc n) connect) x)
        ≡ Iso.fun (fst K.lower-coefficient)
          (Iso.fun (fst (GrIso-πΩ-π {A = Lower} (suc (suc n))))
            (Iso.fun (fst (GrIso-πΩ-π {A = Ω Lower} (suc n))) x))
    connect-formula x = formula (fst (πHom (suc n) connect) x)
      ∙ cong (Iso.fun (fst K.coefficient)) (PiNatural.one (suc n) K.connect x)
      ∙ K.formula (Iso.fun (fst (GrIso-πΩ-π {A = Ω Lower} (suc n))) x)

  double-lower-coefficient : GroupIso (πGr (suc n) (Ω (Ω Lower))) (AbGroup→Group C)
  double-lower-coefficient = compGroupIso
    (GrIso-πΩ-π {A = Ω Lower} (suc n)) K.loop-lower-coefficient

  connect-isomorphism : GroupIso (πGr (suc n) (Ω (Ω Lower))) (πGr (suc n) (Ω Layer))
  connect-isomorphism = Connect.specified-iso double-lower-coefficient coefficient
    (πHom (suc n) connect) connect-formula
