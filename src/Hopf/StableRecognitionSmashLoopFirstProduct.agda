{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopFirstProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (πGr; π'∘∙Hom; π'Gr≅πGr; GrIso-πΩ-π)
import Cubical.HITs.SetTruncation as ST
import Sphere.EMEval as Sphere
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashHomotopyPairing as Raw
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopReassociationNormalization as Normalize
import Hopf.StableRecognitionLoopCoordinateSuccessor as Coordinates

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (n m : ℕ) where
  private
    k = suc (suc n)
    module F = First.At X Y Z μ
    module L = Relative.At (Ω X) Y Z F.loop-first n m
    module P = Integral.At X Y Z μ (suc n) m
    module RL = Raw.At (Ω X) Y (Ω Z) F.loop-first n m
    module RP = Raw.At X Y Z μ (suc n) m
    module C = Coordinates.At Z

  opaque
    raw-reassociated : (x : fst RL.First) (y : fst RL.Second)
      → fst (π'∘∙Hom (suc m) (Reassociate.map k Z)) (RL.product x y)
        ≡ RP.product (Iso.fun (fst (Reassociate.group-coordinate (suc n) X)) x) y
    raw-reassociated = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ p g → cong ST.∣_∣₂
        (sym (∘∙-assoc (Reassociate.map k Z) (fst (RL.M.adjoint k) p) g)
         ∙ cong (λ h → fst h p ∘∙ g) (F.adjoint k)))

    raw : (x : fst RL.First) (y : fst RL.Second)
      → fst (π'∘∙Hom (suc m) (Reassociate.map k Z)) (RL.product x y)
        ≡ RP.product (Iso.fun (fst (GrIso-πΩ-π {A = X} (suc n))) x) y
    raw x y = raw-reassociated x y
      ∙ cong (λ z → RP.product z y) (Normalize.group-coordinate (suc n) X x)

    target : (z : fst RL.Target)
      → fst L.shift (fst L.P.target-map z)
        ≡ C.convert k m
          (fst P.target-map (fst (π'∘∙Hom (suc m) (Reassociate.map k Z)) z))
    target z = C.value k m
        (Iso.fun (fst (π'Gr≅πGr (suc m) ((Ω^ k) (Ω Z)))) z)
      ∙ cong (λ w → C.convert k m
          (Iso.fun (fst (Integral.loop-coordinate Z (suc k) m)) w))
          (sym (Sphere.π-sphere-natural (suc m) (Reassociate.map k Z) z))

    -- Looping the first input adds no sign for these selected
    -- coordinates.  The sole reindexing is the displayed Nat transport.
    product : (x : fst (Integral.π-module (Ω X) n))
      (y : fst (Integral.π-module Y m))
      → L.product x y
        ≡ C.convert k m
          (P.product (Iso.fun (fst (GrIso-πΩ-π {A = X} (suc n))) x) y)
    product x y = target (RL.product x (fst L.P.source-coordinate y))
      ∙ cong (λ z → C.convert k m (fst P.target-map z))
          (raw x (fst L.P.source-coordinate y))
