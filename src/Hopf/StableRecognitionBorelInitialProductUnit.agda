{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialProductUnit where

-- The actual native P0 multiplication, on an arbitrary right class.
-- This consumes the full ordinary unit law, not a spanning assertion.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
import Hopf.StableRecognitionFirstPageOrdinary as First
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionBorelOrdinaryFirstPageUnit as Unit
import Hopf.StableRecognitionBorelInitialTargetCoordinates as Target
import Hopf.StableRecognitionBorelInitialProductCoordinates as Product

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (q : ℕ) where
  private module U = Unit.At B F connected q

  ordinary-unit = U.ordinary-unit

  module InDegree (n j p : ℕ) where
    private
      module X = First.At B F connected n 0 0
      module Y = First.At B F connected j p q
      module T = Target.At B F connected n j 0 p 0 q
      module A = Product.At B F connected n j 0 p 0 q
      module P = U.InDegree n j p
      module C = A.WithPath P.target-layer-path

    product = A.initial-product
    output = A.output
    ordinary = A.native-ordinary

    opaque
      formula : (x : fst (Pages.Sections.E (typ B) F T.M zero T.a n))
        (y : fst (Pages.Sections.E (typ B) F T.N zero T.b j))
        → Iso.fun (fst X.actual-first-page) x ≡ ordinary-unit
        → ordinary (Bilinear.value product x y) ≡ Iso.fun (fst Y.actual-first-page) y
      formula x y unit-coordinate = C.value x y ∙ P.formula x y unit-coordinate
