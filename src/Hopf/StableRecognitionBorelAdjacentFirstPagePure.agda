{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelAdjacentFirstPagePure where

-- Put the SAME original adjacent relative product into the target
-- FirstPage object.  The complete target layer family is transported,
-- and the original normalized coefficient Iso follows that transport.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; predℕ; _+_; isSetℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadSectionLayers as Sections
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport
import Hopf.StableRecognitionBorelPointedFamilyTransport as Carry
import Hopf.StableRecognitionBorelSectionLayerTarget as Target
import Hopf.StableRecognitionBorelActualSectionPure as Actual

module At (B : Type) (F : B → Type) (q r : ℕ)
  (c : (b : B) → Cohomology.coHom q ℤ/2 (F b))
  (d : (b : B) → Cohomology.coHom r ℤ/2 (F b)) where
  private
    module C (b : B) = Coefficients.Coefficients (F b) q r
    module E = Local.At B C.E
    module T = Transport.At B C.E
    module A = Actual.At B F q r c d

  module InDegree (n j p s : ℕ) where
    private
      module P = A.InDegree n j p s
      degree = Mapping.height (suc (suc n)) j
      t = p +' s
      old = suc (Mapping.height (suc (suc (n + p))) (j + s))
      new = suc degree + t
      a = suc (suc degree)
      module X = Sections.FirstPage B F n p q
      module Y = Sections.FirstPage B F j s r
      module Z = Sections.FirstPage B F (suc degree) t (q +' r)

      Layer : ℕ → Pointed₀
      Layer h = Sections.Family.ActualLayer B F h (q +' r)

      layer-coordinate : (h : ℕ) → Layer h →∙ E.Cochains (suc (suc h))
      layer-coordinate h = ≃∙map (Sections.Family.layer-to-sections B F h (q +' r))

    target-layer-path : old ≡ new
    target-layer-path = cong predℕ P.target-carry

    private
      module Move = Target.At B C.E Layer layer-coordinate (suc degree) t old
        target-layer-path (cong suc P.target-carry)

    target-layer-map : Layer old →∙ Z.L.ActualLayer
    target-layer-map = Move.layer-map

    opaque
      target-coordinate : P.target ≡ ≃∙map Z.L.layer-to-sections ∘∙ target-layer-map
      target-coordinate = Move.square

      target-value : (z : fst (πGr a (Layer old)))
        → Iso.fun (fst Z.actual-first-page-group) (fst (πHom a target-layer-map) z)
          ≡ P.target-value z
      target-value = Move.value

    product : fst (πGr (suc n) X.L.ActualLayer) → fst (πGr (suc j) Y.L.ActualLayer)
      → fst (πGr a Z.L.ActualLayer)
    product x y = fst (πHom a target-layer-map) (P.product x y)

    opaque
      formula : (x : fst (πGr (suc n) X.L.ActualLayer)) (y : fst (πGr (suc j) Y.L.ActualLayer))
        (u : Cohomology.coHom p ℤ/2 B) (v : Cohomology.coHom s ℤ/2 B)
        → Iso.fun (fst X.actual-first-page-group) x ≡ A.insert-left p u
        → Iso.fun (fst Y.actual-first-page-group) y ≡ A.insert-right s v
        → Iso.fun (fst Z.actual-first-page-group) (product x y)
          ≡ A.insert-target t (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)
      formula x y u v x-pure y-pure = target-value (P.product x y)
        ∙ P.formula x y u v x-pure y-pure
