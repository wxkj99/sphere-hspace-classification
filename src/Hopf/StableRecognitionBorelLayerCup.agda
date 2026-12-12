{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerCup where

-- The specified coefficient-cup candidate on the ACTUAL normalized
-- adjacent mapping layers.  Both input coordinates and the output
-- coordinate are the previously constructed actual equivalences.
-- This file constructs the candidate; equality with the geometric
-- relative pairing still requires its lowest-coefficient computation.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Tactics.NatSolver
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionBorelCoefficientCup as Cup
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelSmashProductTransfer as Transfer

module At (A : Type) (n j q r : ℕ) where
  private
    k = suc (suc n)
    l = suc (suc j)
    degree = Mapping.height k j
    module C = Cup.Coefficients A q r
    module L = Layers.At A n j q r
    module T = Transfer.At C.C C.D C.E n j L.X L.Y (Ω L.Target)
      L.left-coordinate L.right-coordinate L.target-coordinate

  target-degree : k +' l ≡ suc (suc degree)
  target-degree = +'≡+ k l ∙ arithmetic ∙ cong (2 +_) (sym (Mapping.height-sum k j))
    where
    arithmetic : k + l ≡ 2 + (k + j)
    arithmetic = solveℕ!

  target-cast : EM∙ C.E (k +' l) →∙ EM∙ C.E (suc (suc degree))
  fst target-cast = subst (EM C.E) target-degree
  snd target-cast = Cohomology.subst-EM-0ₖ target-degree

  standard : EM∙ C.C k ⋀∙ EM∙ C.D l →∙ EM∙ C.E (suc (suc degree))
  standard = target-cast ∘∙ C.Operation.smash k l

  candidate : L.X ⋀∙ L.Y →∙ Ω L.Target
  candidate = ≃∙map (invEquiv∙ L.target-coordinate) ∘∙
    (standard ∘∙
      (≃∙map (invEquiv∙ L.left-coordinate) ⋀→∙ ≃∙map (invEquiv∙ L.right-coordinate)))

  opaque
    selected-coordinate : T.conjugate candidate ≡ standard
    selected-coordinate = ⋀→∙Homogeneous≡ (isHomogeneousEM {G = C.E} (suc (suc degree)))
      (λ x y →
        secEq (fst L.target-coordinate)
          (fst standard (inr
            (invEq (fst L.left-coordinate) (fst (fst L.left-coordinate) x) ,
             invEq (fst L.right-coordinate) (fst (fst L.right-coordinate) y))))
        ∙ cong (λ xy → fst standard (inr xy))
          (λ i → retEq (fst L.left-coordinate) x i , retEq (fst L.right-coordinate) y i))

module Family (B : Type) (F : B → Type) (n j q r : ℕ) where
  private
    module L = Layers.Family B F n j q r

  candidate : L.Pairings
  candidate b = At.candidate (F b) n j q r

  -- This is precisely the original dependent-fiber section assembly.
  -- The family is defined before taking any homotopy group.
  section-candidate = L.section-pairing candidate
