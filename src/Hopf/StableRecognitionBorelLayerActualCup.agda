{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLayerActualCup where

-- The ORIGINAL adjacent relative pairing is the actual fiber-cup
-- candidate as a COMPLETE pointed map.  Lowest-product detection is
-- used only after calculating every input in the original LES and
-- Mapping coordinates.  The family equality precedes section assembly.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionBorelLayerProductFaithfulness as Layers
import Hopf.StableRecognitionBorelLayerPairingDegrees as Degrees
import Hopf.StableRecognitionBorelLayerPairingCoefficient as Coefficient
import Hopf.StableRecognitionBorelLayerOrdinaryCup as Ordinary
import Hopf.StableRecognitionBorelMappingLayerConnect as Connect
import Hopf.StableRecognitionBorelMappingLayerLoop as Loop
import Hopf.StableRecognitionBorelLayerCup as Candidate
import Hopf.StableRecognitionBorelLayerCupCoordinates as CandidateCoordinates

module At (A : Type) (n j q r : ℕ) where
  private
    d = Mapping.height (suc (suc n)) j
    module G = Layers.At A n j q r
    module D = Degrees.At A n j q r
    module C = Coefficient.At A n j q r
    module O = Ordinary.At A n j q r
    module L = Connect.At A n q
    module R = Connect.At A j r
    module T = Loop.At A d (q +' r)
    module U = Candidate.At A n j q r
    module V = CandidateCoordinates.At A n j q r

    left-value : (x : fst (πGr (suc n) G.X))
      → Iso.fun (fst L.lower-coefficient)
          (Iso.fun (fst (GrIso-πΩ-π {A = L.Lower} (suc n))) (C.left-lift x))
        ≡ Iso.fun (fst L.coefficient) x
    left-value x = sym (L.formula (C.left-lift x))
      ∙ cong (Iso.fun (fst L.coefficient)) (Iso.sec (fst L.connect-isomorphism) x)

    right-value : (y : fst (πGr (suc j) G.Y))
      → Iso.fun (fst R.lower-coefficient)
          (Iso.fun (fst (GrIso-πΩ-π {A = R.Lower} (suc j))) (C.right-lift y))
        ≡ Iso.fun (fst R.coefficient) y
    right-value y = sym (R.formula (C.right-lift y))
      ∙ cong (Iso.fun (fst R.coefficient)) (Iso.sec (fst R.connect-isomorphism) y)

  opaque
    coefficient-cup : (x : fst (πGr (suc n) G.X)) (y : fst (πGr (suc j) G.Y))
      → Iso.fun (fst T.coefficient) (C.product x y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r}
          (Iso.fun (fst L.coefficient) x) (Iso.fun (fst R.coefficient) y)
    coefficient-cup x y = C.all-inputs x y
      ∙ O.formula
          (Iso.fun (fst (GrIso-πΩ-π {A = L.Lower} (suc n))) (C.left-lift x))
          (Iso.fun (fst (GrIso-πΩ-π {A = R.Lower} (suc j))) (C.right-lift y))
      ∙ cong₂ (Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = r}) (left-value x) (right-value y)

    same-products : G.SameProduct D.original U.candidate
    same-products x y = isoFunInjective (fst T.coefficient) _ _
      (coefficient-cup x y ∙ sym (V.actual-formula x y))

    equality : D.original ≡ U.candidate
    equality = G.faithful D.original U.candidate same-products

module Family (B : Type) (F : B → Type) (n j q r : ℕ) where
  private
    module G = Layers.Family B F n j q r
    module D (b : B) = Degrees.At (F b) n j q r
    module U (b : B) = Candidate.At (F b) n j q r

  original candidate : G.Pairings
  original b = D.original b
  candidate b = U.candidate b

  opaque
    equality : original ≡ candidate
    equality = funExt λ b → At.equality (F b) n j q r

    sections-equality : G.section-pairing original ≡ G.section-pairing candidate
    sections-equality = cong G.section-pairing equality
