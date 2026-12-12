{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashPairingEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Group.Base using (πHom)
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashPairingPostNaturality as Natural

-- The implemented curry/loop pairing is the actual π-image of one
-- specified universal smash class.  This makes proved π-map equalities
-- applicable to the implemented bilinear products without replacing
-- their sphere or loop-coordinate conventions.
module At (X Y : Pointed₀) (n m : ℕ) where
  Domain : Pointed₀
  Domain = X ⋀∙ Y

  module Universal = Integral.At X Y Domain (idfun∙ Domain) n m

  module On (Z : Pointed₀) (μ : Domain →∙ Z) (homogeneous : isHomogeneous Z) where
    private
      module P = Integral.At X Y Z μ n m
      module N = Natural.At.InDegree X Y Domain Z (idfun∙ Domain) μ homogeneous n m

    opaque
      evaluation : (x : fst (Integral.π-module X n)) (y : fst (Integral.π-module Y m))
        → P.product x y ≡ fst (πHom (suc Universal.degree) μ) (Universal.product x y)
      evaluation x y = cong (λ h → Integral.At.product X Y Z h n m x y)
          (sym (∘∙-idˡ μ))
        ∙ N.product x y
