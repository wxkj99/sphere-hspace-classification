{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadFirstPageRaise where

-- One actual coefficient-height raise is the identity in the specified
-- local-cohomology first-page coordinates.  The original next Family
-- coordinate is retained by a full GroupIso PathP, not replaced by an
-- unspecified isomorphism of the same groups.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; compGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; πIso; GrIso-πΩ-π)
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionWhiteheadRaiseSectionsNormalization as Normalize
import Hopf.StableRecognitionWhiteheadRaiseSectionLayers as Raise
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalCoefficientStepSum as Step
import Hopf.StableRecognitionLoopReassociationNormalization as Reassociate
import Hopf.StableRecognitionPiLoopNaturality as Natural
import Hopf.StableRecognitionFiberNaturality as Compose

module At (B : Type) (F : B → Type) (j p q : ℕ) where
  private
    module S = Sections.FirstPage B F j p q
    module T = Sections.FirstPage B F (suc j) p q
    module N = Normalize.At B F (j + p) q
    module R = Raise.At B F N.M N.a
    module H = Local.At B N.Coefficient

  target-coordinate : GroupIso (πGr (suc (suc j)) (fiber∙ R.target))
    (AbGroup→Group (H.group p))
  target-coordinate = compGroupIso
    (GroupEquiv→GroupIso (πIso N.target-coordinate (suc (suc j))))
    (H.coefficientGroupIso-sum (suc (suc j)) p)

  target-path : PathP
    (λ i → GroupIso (πGr (suc (suc j))
      (Layers.Sections.Layer B F (N.degree i) (suc N.a)
        , Layers.Sections.layer-point B F (N.degree i) (suc N.a)))
      (AbGroup→Group (H.group p)))
    T.actual-first-page-group target-coordinate
  target-path i = compGroupIso
    (GroupEquiv→GroupIso (πIso (N.target-path i) (suc (suc j))))
    (H.coefficientGroupIso-sum (suc (suc j)) p)

  private
    source-coefficient : π (suc (suc j)) (H.Cochains N.h) → H.H p
    source-coefficient = Iso.fun (fst (H.coefficientGroupIso-sum (suc j) p))
    target-coefficient : π (suc (suc (suc j))) (H.Cochains (suc N.h)) → H.H p
    target-coefficient = Iso.fun (fst (H.coefficientGroupIso-sum (suc (suc j)) p))
    raised-action : π (suc (suc j)) (fiber∙ R.source)
      → π (suc (suc j)) (Ω (fiber∙ R.target))
    raised-action = fst (πHom (suc j) (≃∙map R.layer-raise))
    loop-action : π (suc (suc j)) (Ω (fiber∙ R.target))
      → π (suc (suc j)) (Ω (H.Cochains (suc N.h)))
    loop-action = fst (πHom (suc j) (Ω→ (≃∙map N.target-coordinate)))

  value : (x : π (suc (suc j)) S.L.ActualLayer)
    → Iso.fun (fst target-coordinate) (Iso.fun (fst (R.coordinate (suc j))) x)
      ≡ Iso.fun (fst S.actual-first-page-group) x
  value x = cong (Iso.fun (fst target-coordinate)) (R.value (suc j) x)
    ∙ cong (Iso.fun (fst target-coordinate))
        (Reassociate.group-coordinate (suc j) (fiber∙ R.target) (raised-action x))
    ∙ cong target-coefficient
        (sym (Natural.one (suc j) (≃∙map N.target-coordinate) (raised-action x)))
    ∙ Step.At.step-coordinate-sum B N.Coefficient (suc j) p (loop-action (raised-action x))
    ∙ cong source-coefficient
        (sym (Compose.π-compose (suc j) (≃∙map (H.step N.h))
            (Ω→ (≃∙map N.target-coordinate)) (raised-action x))
          ∙ sym (Compose.π-compose (suc j)
            (≃∙map (H.step N.h) ∘∙ Ω→ (≃∙map N.target-coordinate))
            (≃∙map R.layer-raise) x)
          ∙ cong (λ f → fst (πHom (suc j) f) x) N.normalized-raise)
