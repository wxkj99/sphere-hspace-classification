{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLoopCoordinateSuccessor where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionPiLoopNaturality as Natural
import Hopf.StableRecognitionLongRelativeLES as Identity

height-successor : (k m : ℕ) → Height.height (suc k) m ≡ suc (Height.height k m)
height-successor zero m = refl
height-successor (suc k) m = height-successor k (suc m)

module At (Z : Pointed₀) where
  convert : (k m : ℕ) → fst (πGr (suc (Height.height (suc k) m)) Z)
    → fst (πGr (suc (suc (Height.height k m))) Z)
  convert k m = subst (λ d → fst (πGr (suc d) Z)) (height-successor k m)

  opaque
    value : (k m : ℕ) (x : fst (πGr (suc m) ((Ω^ k) (Ω Z))))
      → Iso.fun (fst (GrIso-πΩ-π {A = Z} (suc (Height.height k m))))
          (Iso.fun (fst (Pairing.loop-coordinate (Ω Z) k m)) x)
        ≡ convert k m
          (Iso.fun (fst (Pairing.loop-coordinate Z (suc k) m))
            (fst (πHom (suc m) (Reassociate.map k Z)) x))
    value zero m x = sym
      (transportRefl _
       ∙ cong (Iso.fun (fst (GrIso-πΩ-π {A = Z} (suc m))))
           (Identity.π-identity (suc m) (Ω Z) x))
    value (suc k) m x =
      value k (suc m) (Iso.fun (fst (GrIso-πΩ-π {A = (Ω^ k) (Ω Z)} (suc m))) x)
      ∙ cong (λ y → convert k (suc m)
          (Iso.fun (fst (Pairing.loop-coordinate Z (suc k) (suc m))) y))
          (sym (Natural.one (suc m) (Reassociate.map k Z) x))
