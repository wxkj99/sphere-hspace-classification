{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelOrdinaryFirstPagePure where

-- The original adjacent product in all three ACTUAL ordinary
-- FirstPage coordinates, on arbitrary pairs of pure insertions.
-- The chosen local coefficient paths preserve the actual fiber cup.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionFirstPageOrdinary as Ordinary
import Hopf.StableRecognitionLocalTrivialization as Trivialization
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCoefficientCup as Coefficients
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalars
import Hopf.StableRecognitionBorelTrivializedScalar as Scalar
import Hopf.StableRecognitionBorelLocalCupTrivialization as Compatibility
import Hopf.StableRecognitionBorelActualSectionPure as Actual
import Hopf.StableRecognitionBorelAdjacentFirstPagePure as Adjacent

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (q r : ℕ) (c : Cohomology.coHom q ℤ/2 (F (pt B)))
  (d : Cohomology.coHom r ℤ/2 (F (pt B))) where
  private
    module C (b : typ B) = Coefficients.Coefficients (F b) q r
    module Double = Two.At ℤ/2 Scalars.field-double
    c-two : (b : typ B) → Two.ExponentTwo (C.C b)
    c-two b = Double.cohomology-double (F b) q
    d-two : (b : typ B) → Two.ExponentTwo (C.D b)
    d-two b = Double.cohomology-double (F b) r
    e-two : (b : typ B) → Two.ExponentTwo (C.E b)
    e-two b = Double.cohomology-double (F b) (q +' r)
    module L = Scalar.At.Lifted B connected C.C c-two c
    module R = Scalar.At.Lifted B connected C.D d-two d
    module TC = Trivialization.Trivialize B connected C.C
    module TD = Trivialization.Trivialize B connected C.D
    module TE = Trivialization.Trivialize B connected C.E
    module Compatible = Compatibility.At B F connected q r

    target-element : (b : typ B) → Cohomology.coHom (q +' r) ℤ/2 (F b)
    target-element b = C.cup b (L.element b) (R.element b)

    target-normal : (b : typ B)
      → subst fst (TE.P.coefficient-path b) (target-element b) ≡ C.cup (pt B) c d
    target-normal b = Compatible.coefficient-square b (L.element b) (R.element b)
      ∙ cong₂ (C.cup (pt B)) (L.normal b) (R.normal b)

    module T = Scalar.At.Section B connected C.E e-two target-element (C.cup (pt B) c d) target-normal
    module A = Actual.At (typ B) F q r L.element R.element
    module P = Adjacent.At (typ B) F q r L.element R.element

  insert-left : (p : ℕ) → Cohomology.coHom p ℤ/2 (typ B)
    → Cohomology.coHom p (C.C (pt B)) (typ B)
  insert-left = L.ordinary-insertion

  insert-right : (s : ℕ) → Cohomology.coHom s ℤ/2 (typ B)
    → Cohomology.coHom s (C.D (pt B)) (typ B)
  insert-right = R.ordinary-insertion

  insert-target : (t : ℕ) → Cohomology.coHom t ℤ/2 (typ B)
    → Cohomology.coHom t (C.E (pt B)) (typ B)
  insert-target = T.ordinary-insertion

  module InDegree (n j p s : ℕ) where
    private
      degree = Mapping.height (suc (suc n)) j
      t = p +' s
      module X = Ordinary.At B F connected n p q
      module Y = Ordinary.At B F connected j s r
      module Z = Ordinary.At B F connected (suc degree) t (q +' r)
      module Product = P.InDegree n j p s

      left-local : (x : fst (πGr (suc n) X.P.L.ActualLayer)) (u : Cohomology.coHom p ℤ/2 (typ B))
        → Iso.fun (fst X.actual-first-page) x ≡ insert-left p u
        → Iso.fun (fst X.P.actual-first-page-group) x ≡ A.insert-left p u
      left-local x u given = isoFunInjective (fst (TC.cohomology p)) _ _
        (given ∙ sym (L.normalization p u))

      right-local : (y : fst (πGr (suc j) Y.P.L.ActualLayer)) (v : Cohomology.coHom s ℤ/2 (typ B))
        → Iso.fun (fst Y.actual-first-page) y ≡ insert-right s v
        → Iso.fun (fst Y.P.actual-first-page-group) y ≡ A.insert-right s v
      right-local y v given = isoFunInjective (fst (TD.cohomology s)) _ _
        (given ∙ sym (R.normalization s v))

    target-layer-path = Product.target-layer-path

    product = Product.product

    opaque
      formula : (x : fst (πGr (suc n) X.P.L.ActualLayer)) (y : fst (πGr (suc j) Y.P.L.ActualLayer))
        (u : Cohomology.coHom p ℤ/2 (typ B)) (v : Cohomology.coHom s ℤ/2 (typ B))
        → Iso.fun (fst X.actual-first-page) x ≡ insert-left p u
        → Iso.fun (fst Y.actual-first-page) y ≡ insert-right s v
        → Iso.fun (fst Z.actual-first-page) (product x y)
          ≡ insert-target t (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)
      formula x y u v x-pure y-pure = cong (Iso.fun (fst (TE.cohomology t)))
          (Product.formula x y u v (left-local x u x-pure) (right-local y v y-pure))
        ∙ T.normalization t (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)

      on-classes : (u : Cohomology.coHom p ℤ/2 (typ B)) (v : Cohomology.coHom s ℤ/2 (typ B))
        → Iso.fun (fst Z.actual-first-page)
            (product (Iso.inv (fst X.actual-first-page) (insert-left p u))
              (Iso.inv (fst Y.actual-first-page) (insert-right s v)))
          ≡ insert-target t (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)
      on-classes u v = formula
        (Iso.inv (fst X.actual-first-page) (insert-left p u))
        (Iso.inv (fst Y.actual-first-page) (insert-right s v)) u v
        (Iso.sec (fst X.actual-first-page) (insert-left p u))
        (Iso.sec (fst Y.actual-first-page) (insert-right s v))
