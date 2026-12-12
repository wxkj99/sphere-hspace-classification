{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionProductRestrictionData where

-- Check the small restriction interface before instantiating the large
-- actual LES modules.  Its fields retain the original product and all
-- three specified restriction maps.

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear

record ProductData {ℓ : Level} {R : Ring ℓ}
  {A B C U V W : LeftModule R ℓ}
  (left : LeftModuleHom A U) (right : LeftModuleHom B V)
  (target : LeftModuleHom C W) (original : Bilinear A B C) : Type ℓ where
  field
    short-product : Bilinear U V W
    restrict-product : (x : fst A) (y : fst B)
      → fst target (Bilinear.value original x y)
        ≡ Bilinear.value short-product (fst left x) (fst right y)
