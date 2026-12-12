{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialProductPure where

-- The actual native P0 product on pure insertions.  This consumes the
-- whole section comparison, original stage/degree transport, and the
-- specified ordinary FirstPage coordinates on all three objects.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionFirstPageOrdinary as First
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionBorelOrdinaryFirstPagePure as Pure
import Hopf.StableRecognitionBorelInitialTargetCoordinates as Target
import Hopf.StableRecognitionBorelInitialProductCoordinates as Product

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (q r : ℕ) (c : Cohomology.coHom q ℤ/2 (F (pt B)))
  (d : Cohomology.coHom r ℤ/2 (F (pt B))) where
  private module P = Pure.At B F connected q r c d

  insert-left = P.insert-left
  insert-right = P.insert-right
  insert-target = P.insert-target

  module InDegree (n j p s : ℕ) where
    private
      module X = First.At B F connected n p q
      module Y = First.At B F connected j s r
      module T = Target.At B F connected n j p s q r
      module A = Product.At B F connected n j p s q r
      module U = P.InDegree n j p s
      module C = A.WithPath U.target-layer-path

    product = A.initial-product
    output = A.output
    ordinary = A.native-ordinary

    opaque
      formula : (x : fst (Pages.Sections.E (typ B) F T.M zero T.a n))
        (y : fst (Pages.Sections.E (typ B) F T.N zero T.b j))
        (u : Cohomology.coHom p ℤ/2 (typ B)) (v : Cohomology.coHom s ℤ/2 (typ B))
        → Iso.fun (fst X.actual-first-page) x ≡ insert-left p u
        → Iso.fun (fst Y.actual-first-page) y ≡ insert-right s v
        → ordinary (Bilinear.value product x y)
          ≡ insert-target (p +' s) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} u v)
      formula x y u v left right = C.value x y ∙ U.formula x y u v left right
