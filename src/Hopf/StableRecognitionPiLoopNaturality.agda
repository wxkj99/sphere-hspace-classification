{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionPiLoopNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; GrIso-πΩ-π)
import Bott.Homotopy.PiIterLoop as Library
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionMappingCoefficients as Height

opaque
  one : {X Y : Pointed₀} (n : ℕ) (f : X →∙ Y) (x : fst (πGr n (Ω X)))
    → Iso.fun (fst (GrIso-πΩ-π {A = Y} n)) (fst (πHom n (Ω→ f)) x)
      ≡ fst (πHom (suc n) f) (Iso.fun (fst (GrIso-πΩ-π {A = X} n)) x)
  one n f = Library.Iso-πΩ-π-nat (suc n) f

  finite : {X Y : Pointed₀} (k m : ℕ) (f : X →∙ Y)
    (x : fst (πGr (suc m) ((Ω^ k) X)))
    → Iso.fun (fst (Pairing.loop-coordinate Y k m))
        (fst (πHom (suc m) (Ω^→ k f)) x)
      ≡ fst (πHom (suc (Height.height k m)) f)
        (Iso.fun (fst (Pairing.loop-coordinate X k m)) x)
  finite zero m f x = refl
  finite {X} {Y} (suc k) m f x =
    cong (Iso.fun (fst (Pairing.loop-coordinate Y k (suc m))))
      (one (suc m) (Ω^→ k f) x)
    ∙ finite k (suc m) f
      (Iso.fun (fst (GrIso-πΩ-π {A = (Ω^ k) X} (suc m))) x)
