{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashPairingTargetTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative

-- A target-stage path transports the complete pointed map.  Its
-- original integral product is transported by the same module path,
-- including the explicit path-iso normalization at reflexivity.
module At {I : Type} (X Y : Pointed₀) (Z : I → Pointed₀) (n m : ℕ) where
  degree : ℕ
  degree = Height.height (suc (suc n)) m

  module Ordinary where
    target-coordinate : {a b : I} (p : a ≡ b)
      → LinearIso (Integral.π-module (Z a) degree) (Integral.π-module (Z b) degree)
    target-coordinate p = path-iso (cong (λ h → Integral.π-module (Z h) degree) p)

    product : {a b : I} (p : a ≡ b) (μ : X ⋀∙ Y →∙ Z a)
      (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
      → Integral.At.product X Y (Z b) (subst (λ h → X ⋀∙ Y →∙ Z h) p μ) n m x y
        ≡ fst (LinearIso.forward (target-coordinate p))
          (Integral.At.product X Y (Z a) μ n m x y)
    product {a} p μ x y = J
      (λ b p → Integral.At.product X Y (Z b)
          (subst (λ h → X ⋀∙ Y →∙ Z h) p μ) n m x y
        ≡ fst (LinearIso.forward (target-coordinate p))
          (Integral.At.product X Y (Z a) μ n m x y))
      (cong (λ h → Integral.At.product X Y (Z a) h n m x y)
          (substRefl {B = λ h → X ⋀∙ Y →∙ Z h} μ)
       ∙ sym (cong (λ e → fst (LinearIso.forward e)
            (Integral.At.product X Y (Z a) μ n m x y))
          (path-iso-refl (Integral.π-module (Z a) degree)))) p

  module Loop where
    target-coordinate : {a b : I} (p : a ≡ b)
      → LinearIso (Integral.π-module (Z a) (suc degree)) (Integral.π-module (Z b) (suc degree))
    target-coordinate p = path-iso (cong (λ h → Integral.π-module (Z h) (suc degree)) p)

    product : {a b : I} (p : a ≡ b) (μ : X ⋀∙ Y →∙ Ω (Z a))
      (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
      → Relative.At.product X Y (Z b) (subst (λ h → X ⋀∙ Y →∙ Ω (Z h)) p μ) n m x y
        ≡ fst (LinearIso.forward (target-coordinate p))
          (Relative.At.product X Y (Z a) μ n m x y)
    product {a} p μ x y = J
      (λ b p → Relative.At.product X Y (Z b)
          (subst (λ h → X ⋀∙ Y →∙ Ω (Z h)) p μ) n m x y
        ≡ fst (LinearIso.forward (target-coordinate p))
          (Relative.At.product X Y (Z a) μ n m x y))
      (cong (λ h → Relative.At.product X Y (Z a) h n m x y)
          (substRefl {B = λ h → X ⋀∙ Y →∙ Ω (Z h)} μ)
       ∙ sym (cong (λ e → fst (LinearIso.forward e)
            (Relative.At.product X Y (Z a) μ n m x y))
          (path-iso-refl (Integral.π-module (Z a) (suc degree))))) p
