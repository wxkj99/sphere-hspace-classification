{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLocalLowestCoordinates where

-- In degree zero, evaluate the ORIGINAL local coefficient coordinate
-- at each base point.  The answer is the original finite EM coefficient
-- of the pointed evaluation map.  All height transports are retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLocalLoopCoordinates as LocalLoops
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionEMLoopCoefficient as Coefficient
import Hopf.StableRecognitionSectionLoopEvaluation as LoopEvaluation

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C

  evaluate : (d : ℕ) (b : B) → L.Cochains d →∙ EM∙ (C b) d
  evaluate d b = (λ f → f b) , refl

  at-zero : (b : B) → L.H 0 → fst (C b)
  at-zero b = ST.rec (AbGroupStr.is-set (snd (C b))) (λ f → f b)

  native : (a : ℕ) → GroupIso (πGr a (L.Cochains (suc a))) (AbGroup→Group (L.group 0))
  native a = subst
    (λ d → GroupIso (πGr a (L.Cochains d)) (AbGroup→Group (L.group 0)))
    (Coefficient.degree a) (L.coefficientGroupIso a 0)

  private
    at-height : (a : ℕ) (b : B)
      (x : fst (πGr a (L.Cochains (Height.height (suc a) 0))))
      → at-zero b (Iso.fun (fst (L.coefficientGroupIso a 0)) x)
        ≡ Iso.fun (fst (Coefficient.coefficient (C b) a))
            (fst (πHom a (evaluate (Height.height (suc a) 0) b)) x)
    at-height a b = ST.elim
      (λ _ → isProp→isSet (AbGroupStr.is-set (snd (C b)) _ _))
      (λ p → LocalLoops.At.value B C (suc a) 0 p b
        ∙ cong (fst (fst (Layers.em-loops (C b) (suc a) 0)))
          (LoopEvaluation.At.value B (λ z → EM∙ (C z) (Height.height (suc a) 0)) (suc a) b p))

  value : (a : ℕ) (b : B) (x : fst (πGr a (L.Cochains (suc a))))
    → at-zero b (Iso.fun (fst (native a)) x)
      ≡ Iso.fun (fst (Coefficient.native (C b) a)) (fst (πHom a (evaluate (suc a) b)) x)
  value a b = transport (λ i → (x : fst (πGr a (L.Cochains (Coefficient.degree a i))))
      → at-zero b (Iso.fun (fst (local-path i)) x)
        ≡ Iso.fun (fst (point-path i)) (fst (πHom a (evaluate (Coefficient.degree a i) b)) x))
    (at-height a b)
    where
    local-path : PathP
      (λ i → GroupIso (πGr a (L.Cochains (Coefficient.degree a i))) (AbGroup→Group (L.group 0)))
      (L.coefficientGroupIso a 0) (native a)
    local-path = subst-filler
      (λ d → GroupIso (πGr a (L.Cochains d)) (AbGroup→Group (L.group 0)))
      (Coefficient.degree a) (L.coefficientGroupIso a 0)

    point-path : PathP
      (λ i → GroupIso (πGr a (EM∙ (C b) (Coefficient.degree a i))) (AbGroup→Group (C b)))
      (Coefficient.coefficient (C b) a) (Coefficient.native (C b) a)
    point-path = subst-filler
      (λ d → GroupIso (πGr a (EM∙ (C b) d)) (AbGroup→Group (C b)))
      (Coefficient.degree a) (Coefficient.coefficient (C b) a)
