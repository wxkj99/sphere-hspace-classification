{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashRelativeIntegralPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.MorphismProperties using (GroupIso→GroupHom)
open import Cubical.Algebra.Module using (LeftModuleHom; compLeftModuleHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (GrIso-πΩ-π)
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionIntegralModules as Integral
open import Hopf.StableRecognitionBilinear using (Bilinear)

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Ω Z) (n m : ℕ) where
  module P = Pairing.At X Y (Ω Z) μ n m

  degree : ℕ
  degree = suc P.degree

  shift : LeftModuleHom (Pairing.π-module (Ω Z) P.degree) (Pairing.π-module Z degree)
  shift = Integral.linear (GroupIso→GroupHom (GrIso-πΩ-π (suc P.degree)))

  product : fst (Pairing.π-module X n) → fst (Pairing.π-module Y m)
    → fst (Pairing.π-module Z degree)
  product x y = fst shift (P.product x y)

  bilinear : Bilinear (Pairing.π-module X n) (Pairing.π-module Y m)
    (Pairing.π-module Z degree)
  Bilinear.value bilinear = product
  Bilinear.left bilinear y = snd (compLeftModuleHom (P.left y) shift)
  Bilinear.right bilinear x = snd (compLeftModuleHom (P.right x) shift)
