{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashUniversalProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πHom; GrIso-πΩ-π)
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingPostNaturality as Post

-- This uses the original sphere and loop coordinates of the integral
-- product.  A product is the image of its universal smash class; the
-- relative product then uses precisely the original loop-removal map.
module At (X Y : Pointed₀) (n m : ℕ) where
  module Universal = Integral.At X Y (X ⋀∙ Y) (idfun∙ (X ⋀∙ Y)) n m

  module To (Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z)
    (homogeneous : isHomogeneous Z) where
    private
      module P = Integral.At X Y Z μ n m
      module N = Post.At.InDegree X Y (X ⋀∙ Y) Z
        (idfun∙ (X ⋀∙ Y)) μ homogeneous n m

    product : (x : fst (Integral.π-module X n))
      (y : fst (Integral.π-module Y m))
      → P.product x y
        ≡ fst (πHom (suc Universal.degree) μ) (Universal.product x y)
    product x y =
      cong (λ h → Integral.At.product X Y Z h n m x y)
        (sym (∘∙-idˡ μ))
      ∙ N.product x y

  module Loops (Z : Pointed₀) (μ : X ⋀∙ Y →∙ Ω Z) where
    private
      module P = Relative.At X Y Z μ n m
      module N = To (Ω Z) μ (isHomogeneousPath _ _)

    product : (x : fst (Integral.π-module X n))
      (y : fst (Integral.π-module Y m))
      → P.product x y
        ≡ Iso.fun (fst (GrIso-πΩ-π {A = Z} (suc Universal.degree)))
          (fst (πHom (suc Universal.degree) μ) (Universal.product x y))
    product x y = cong (fst P.shift) (N.product x y)
