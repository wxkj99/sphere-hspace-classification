{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSectionLayerTarget where

-- Freeze the WHOLE layer-path/EM-cast/actual-pi-coordinate diagram at
-- arbitrary section coordinates, before inserting Whitehead layers.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry
import Hopf.StableRecognitionBorelSectionFamilyShift as Shift

module At (B : Type) (C : B → AbGroup ℓ-zero)
  (Layer : ℕ → Pointed₀)
  (coordinate : (h : ℕ) → Layer h →∙ Local.At.Cochains B C (suc (suc h)))
  (a t old : ℕ) (layer-path : old ≡ a + t)
  (height-path : suc (suc old) ≡ suc (suc a) + t) where
  private
    module L = Local.At B C
    module T = Transport.At B C

  layer-map : Layer old →∙ Layer (a + t)
  layer-map = Carry.carry (cong Layer layer-path)

  target : Layer old →∙ L.Cochains (suc (suc a) + t)
  target = T.cast height-path ∘∙ coordinate old

  opaque
    square : target ≡ coordinate (a + t) ∘∙ layer-map
    square = cong (_∘∙ coordinate old)
        (cong T.cast (isSetℕ _ _ height-path (cong (λ h → suc (suc h)) layer-path)))
      ∙ Shift.At.coordinate B C Layer (λ h → suc (suc h)) coordinate layer-path

    value : (z : fst (πGr (suc a) (Layer old)))
      → Iso.fun (fst (L.coefficientGroupIso-sum (suc a) t))
          (fst (πHom (suc a) (coordinate (a + t))) (fst (πHom (suc a) layer-map) z))
        ≡ Iso.fun (fst (L.coefficientGroupIso-sum (suc a) t))
          (fst (πHom (suc a) target) z)
    value z = sym (cong (Iso.fun (fst (L.coefficientGroupIso-sum (suc a) t)))
      (cong (λ f → fst (πHom (suc a) f) z) square
       ∙ Fiber.π-compose (suc a) (coordinate (a + t)) layer-map z))
