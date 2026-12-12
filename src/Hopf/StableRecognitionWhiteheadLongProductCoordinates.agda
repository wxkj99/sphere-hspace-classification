{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongProductCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.Base using (πHom)
open import Hopf.StableRecognitionBilinear using (Bilinear)
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionRelativePairingCoordinates as Coordinates
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Original
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections

-- Exact original long-relative integral product to strict section
-- product coordinates.  The three equivalences are precisely those
-- already used by LongIntegralPairing.Actual, with their point paths.
module At (B : Type) (F : B → Type) (M N a b s n m : ℕ) where
  private
    module O = Original.Actual B F M N a b s n m
    module S = Sections.At B F M N a b (suc s)
    module P = Relative.At S.left-layer S.right-layer S.target-layer S.pairing n m
    module C = Coordinates.At O.left-space O.right-space O.target-space
      S.left-layer S.right-layer S.target-layer
      O.left-coordinate O.right-coordinate O.target-coordinate S.pairing
    module D = C.InDegree n m

  degree : ℕ
  degree = O.degree

  left-forward : fst (Integral.π-module O.left-space n)
    → fst (Integral.π-module S.left-layer n)
  left-forward = fst (πHom (suc n) (≃∙map O.left-coordinate))

  right-forward : fst (Integral.π-module O.right-space m)
    → fst (Integral.π-module S.right-layer m)
  right-forward = fst (πHom (suc m) (≃∙map O.right-coordinate))

  target-forward : fst (Integral.π-module O.target-space degree)
    → fst (Integral.π-module S.target-layer degree)
  target-forward = fst (πHom (suc degree) (≃∙map O.target-coordinate))

  opaque
    space-square : Ω→ (≃∙map O.target-coordinate) ∘∙ O.pairing
      ≡ S.pairing ∘∙ (≃∙map O.left-coordinate ⋀→∙ ≃∙map O.right-coordinate)
    space-square = C.square

    product : (x : fst (Integral.π-module O.left-space n))
      (y : fst (Integral.π-module O.right-space m))
      → target-forward (Bilinear.value O.bilinear x y)
        ≡ P.product (left-forward x) (right-forward y)
    product = D.product
