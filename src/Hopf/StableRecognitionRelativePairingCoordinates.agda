{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativePairingCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (πHom)
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativePairingNaturality as Natural

-- The target equivalence and its inverse cancel as POINTED maps.
-- Naturality then uses the original chosen sphere/loop coordinates.
module At (X Y Z X' Y' Z' : Pointed₀)
  (left : X ≃∙ X') (right : Y ≃∙ Y') (target : Z ≃∙ Z')
  (μ : X' ⋀∙ Y' →∙ Ω Z') where
  private
    inputs : X ⋀∙ Y →∙ X' ⋀∙ Y'
    inputs = ≃∙map left ⋀→∙ ≃∙map right
    inverse-target = ≃∙map (invEquiv∙ target)

  pairing : X ⋀∙ Y →∙ Ω Z
  pairing = Ω→ inverse-target ∘∙ (μ ∘∙ inputs)

  opaque
    square : Ω→ (≃∙map target) ∘∙ pairing ≡ μ ∘∙ inputs
    square = sym (∘∙-assoc (Ω→ (≃∙map target)) (Ω→ inverse-target) (μ ∘∙ inputs))
      ∙ cong (_∘∙ (μ ∘∙ inputs)) (sym (Ω→∘∙ (≃∙map target) inverse-target))
      ∙ cong (λ h → Ω→ h ∘∙ (μ ∘∙ inputs)) (snd (≃∙→ret/sec∙ target))
      ∙ cong (_∘∙ (μ ∘∙ inputs)) (Identity.loop-identity Z')
      ∙ ∘∙-idʳ (μ ∘∙ inputs)

  module InDegree (n m : ℕ) where
    private
      module N = Natural.At X Y Z X' Y' Z'
        (≃∙map left) (≃∙map right) (≃∙map target) pairing μ square n m

    opaque
      product : (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
        → fst (πHom (suc N.P.degree) (≃∙map target)) (N.P.product x y)
          ≡ N.Q.product (fst (πHom (suc n) (≃∙map left)) x)
              (fst (πHom (suc m) (≃∙map right)) y)
      product = N.product
