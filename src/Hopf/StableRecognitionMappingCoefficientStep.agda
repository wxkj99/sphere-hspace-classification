{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionMappingCoefficientStep where

-- Actual Mapping.coefficientGroupIso under one EM height increase.
-- The target is the SAME specified GroupIso transported along the
-- explicit height equality, rather than an arbitrary coefficient iso.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (≃∙→ret/sec∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; GrIso-πΩ-π)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionFiniteDecoderStep as Finite
import Hopf.StableRecognitionFiniteDecoderCohomology as General
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopReassociationNormalization as Standard

module At (A : Type) where
  private
    module M = Mapping.At A
    module G = General.At (Mapping.Mapping A) (λ q → ≃∙map (M.step q))

    step-at : (a q : ℕ)
      → Ω (Mapping.Mapping A (suc (Mapping.height (suc a) q)))
        →∙ Mapping.Mapping A (Mapping.height (suc a) q)
    step-at a q = ≃∙map (M.step (Mapping.height (suc a) q))

    raise-at : (a q : ℕ)
      → Mapping.Mapping A (Mapping.height (suc a) q)
        →∙ Ω (Mapping.Mapping A (suc (Mapping.height (suc a) q)))
    raise-at a q = ≃∙map (invEquiv∙ (M.step (Mapping.height (suc a) q)))

  decoder-selected : (a q : ℕ)
    → Finite.At.decode (Mapping.Mapping A) (λ q → ≃∙map (M.step q)) a q
      ≡ ≃∙map (M.coordinates∙ a q)
  decoder-selected zero q = refl
  decoder-selected (suc a) q = cong (≃∙map (M.step q) ∘∙_)
    (cong Ω→ (decoder-selected a (suc q)))

  private
    coefficient-selected : (a q : ℕ)
      (x : π (suc a) (Mapping.Mapping A (Mapping.height (suc a) q)))
      → G.coefficient a q x ≡ Iso.fun (fst (M.coefficientGroupIso a q)) x
    coefficient-selected a q = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (cong (λ h → fst h p) (decoder-selected (suc a) q)))

  higher-coordinate : (a q : ℕ)
    → GroupIso (πGr (suc a) (Mapping.Mapping A (suc (Mapping.height (suc a) q))))
      (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A))
  higher-coordinate a q = subst
    (λ d → GroupIso (πGr (suc a) (Mapping.Mapping A d))
      (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A)))
    (Finite.height-suc (suc a) q) (M.coefficientGroupIso (suc a) q)

  higher-value : (a q : ℕ)
    (x : π (suc (suc a)) (Mapping.Mapping A (suc (Mapping.height (suc a) q))))
    → Iso.fun (fst (higher-coordinate a q)) x ≡ G.higher a q x
  higher-value a q = transport
    (λ i → (x : π (suc (suc a)) (Mapping.Mapping A (Finite.height-suc (suc a) q i)))
      → Iso.fun (fst (coordinate-path i)) x ≡ G.raised-filler a q i x)
    (λ x → sym (coefficient-selected (suc a) q x))
    where
    coordinate-path : PathP
      (λ i → GroupIso (πGr (suc a) (Mapping.Mapping A (Finite.height-suc (suc a) q i)))
        (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A)))
      (M.coefficientGroupIso (suc a) q) (higher-coordinate a q)
    coordinate-path = subst-filler
      (λ d → GroupIso (πGr (suc a) (Mapping.Mapping A d))
        (AbGroup→Group (Cohomology.coHomGr q ℤ/2 A)))
      (Finite.height-suc (suc a) q) (M.coefficientGroupIso (suc a) q)

  step-coordinate : (a q : ℕ)
    (x : π (suc a) (Ω (Mapping.Mapping A (suc (Mapping.height (suc a) q)))))
    → Iso.fun (fst (higher-coordinate a q))
        (Iso.fun (fst (GrIso-πΩ-π {A = Mapping.Mapping A (suc (Mapping.height (suc a) q))} a)) x)
      ≡ Iso.fun (fst (M.coefficientGroupIso a q))
        (fst (πHom a (step-at a q)) x)
  step-coordinate a q x = higher-value a q _ ∙ G.step-coordinate a q x
    ∙ coefficient-selected a q (fst (πHom a (step-at a q)) x)

  raise-coordinate : (a q : ℕ)
    (x : π (suc a) (Mapping.Mapping A (Mapping.height (suc a) q)))
    → Iso.fun (fst (higher-coordinate a q))
        (Iso.fun (fst (GrIso-πΩ-π {A = Mapping.Mapping A (suc (Mapping.height (suc a) q))} a))
          (fst (πHom a (raise-at a q)) x))
      ≡ Iso.fun (fst (M.coefficientGroupIso a q)) x
  raise-coordinate a q x = higher-value a q _
    ∙ G.raise-coordinate a q (≃∙map (invEquiv∙ (M.step (Mapping.height (suc a) q))))
      (snd (≃∙→ret/sec∙ (M.step (Mapping.height (suc a) q)))) x
    ∙ coefficient-selected a q x

  raise-recursive : (a q : ℕ)
    (x : π (suc a) (Mapping.Mapping A (Mapping.height (suc a) q)))
    → Iso.fun (fst (higher-coordinate a q))
        (Iso.fun (fst (Reassociate.group-coordinate a
          (Mapping.Mapping A (suc (Mapping.height (suc a) q)))))
          (fst (πHom a (raise-at a q)) x))
      ≡ Iso.fun (fst (M.coefficientGroupIso a q)) x
  raise-recursive a q x = cong (Iso.fun (fst (higher-coordinate a q)))
      (Standard.group-coordinate a (Mapping.Mapping A (suc (Mapping.height (suc a) q))) _)
    ∙ raise-coordinate a q x
