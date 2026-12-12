{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashRelativeSigns where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Module using (IsLeftModuleHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
open import Hopf.StableRecognitionBilinear using (Bilinear)
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionSmashPairingPostNaturality as Post
import Hopf.StableRecognitionLESBasicSign as Sign
import Hopf.StableRecognitionLoopSigns as Loops
import Hopf.StableRecognitionLoopSignHomotopy as Signs

-- Signs of the ORIGINAL integral relative product.  In particular a
-- genuine inversion of its output loop induces the ordinary group
-- inverse after the specified GrIso-πΩ-π coordinate; it is not erased.
module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Ω Z) (n m : ℕ) where
  module P = Relative.At X Y Z μ n m

  left : (negative : Bool) (x : fst (Integral.π-module X n))
    (y : fst (Integral.π-module Y m))
    → P.product (Sign.sign negative (πGr (suc n) X) x) y
      ≡ Sign.sign negative (πGr (suc P.degree) Z) (P.product x y)
  left false x y = refl
  left true x y = IsLeftModuleHom.pres- (Bilinear.left P.bilinear y) x

  right : (negative : Bool) (x : fst (Integral.π-module X n))
    (y : fst (Integral.π-module Y m))
    → P.product x (Sign.sign negative (πGr (suc m) Y) y)
      ≡ Sign.sign negative (πGr (suc P.degree) Z) (P.product x y)
  right false x y = refl
  right true x y = IsLeftModuleHom.pres- (Bilinear.right P.bilinear x) y

  module Output (negative : Bool) where
    module Q = Relative.At X Y Z (Loops.signed negative Z ∘∙ μ) n m
    private
      module N = Post.At.InDegree X Y (Ω Z) (Ω Z) μ
        (Loops.signed negative Z) (isHomogeneousPath _ _) n m

    opaque
      product : (x : fst (Integral.π-module X n))
        (y : fst (Integral.π-module Y m))
        → Q.product x y
          ≡ Sign.sign negative (πGr (suc P.degree) Z) (P.product x y)
      product x y = cong (fst P.shift) (N.product x y)
        ∙ cong (fst P.shift)
          (Signs.homotopy negative (suc P.P.degree) Z (P.P.product x y))
        ∙ Signs.homomorphic negative
          (GroupIso→GroupHom (GrIso-πΩ-π {A = Z} (suc P.P.degree)))
          (P.P.product x y)
