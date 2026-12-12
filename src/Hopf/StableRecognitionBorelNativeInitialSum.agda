{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelNativeInitialSum where

-- The original native P0 product in the literal physical sum degrees.
-- The PlusBis-to-Nat paths change the complete ordinary decoder and
-- both specified ordinary cups, not the underlying page multiplication.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; _+_; module PlusBis)
open PlusBis using (_+'_; +'≡+)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Connected using (isConnected)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionDerivedPairingCoordinates as Pair
import Hopf.StableRecognitionOffsetFirstPageCoordinates as Ordinary
import Hopf.StableRecognitionBorelNativeInitialPure as Pure
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion
import Hopf.StableRecognitionBorelOrdinaryDegreeTransport as Transport

module At (B : Pointed₀) (F : typ B → Type) (connected : isConnected 3 (typ B))
  (q r : ℕ) (c : Cohomology.coHom q ℤ/2 (F (pt B)))
  (d : Cohomology.coHom r ℤ/2 (F (pt B))) where
  private
    module P = Pure.At B F connected q r c d
    module I = Insertion.On (typ B) (F (pt B))

  module InDegree (p s : ℕ) where
    private
      module A = P.InDegree p s
      module T = Ordinary.At B F connected (p + s) (q + r)

    LeftIndex = A.LeftIndex
    RightIndex = A.RightIndex
    left-module = A.left-module
    right-module = A.right-module
    left-ordinary = A.left-ordinary
    right-ordinary = A.right-ordinary

    output : LeftIndex → RightIndex → T.Index
    output ((M , a) , large-a) ((N , b) , large-b) = M + N , Pair.product-coordinates a b

    product = A.product

    target-ordinary : (i : LeftIndex) (j : RightIndex)
      → fst (T.module-at (output i j)) → fst T.TargetGroup
    target-ordinary i j = Iso.fun (fst (T.ordinary (output i j)))

    opaque
      formula : (i : LeftIndex) (j : RightIndex)
        (x : fst (left-module i)) (y : fst (right-module j))
        (u : Cohomology.coHom p ℤ/2 (typ B)) (v : Cohomology.coHom s ℤ/2 (typ B))
        → left-ordinary i x ≡ I.insert p q c u
        → right-ordinary j y ≡ I.insert s r d v
        → target-ordinary i j (Bilinear.value (product i j) x y)
          ≡ I.insert (p + s) (q + r) (I.fiber-cup q r c d) (I.base-cup p s u v)
      formula i j x y u v left right = Move.value (Bilinear.value (product i j) x y)
        ∙ cong Move.cast (A.formula i j x y u v left right)
        ∙ I.cup-cast p s q r c d u v
        where
        source : Coordinates (fst (output i j)) zero (p +' s) (q +' r)
        source = snd (A.output i j)
        target : Coordinates (fst (output i j)) zero (p + s) (q + r)
        target = snd (output i j)
        module Move = Transport.At.Along B F connected
          (fst (output i j)) (Coordinates.a target) (Coordinates.k target)
          (p +' s) (q +' r) (p + s) (q + r) (+'≡+ p s) (+'≡+ q r)
          (Coordinates.stage source) (Coordinates.degree source)
          (Coordinates.stage target) (Coordinates.degree target)
