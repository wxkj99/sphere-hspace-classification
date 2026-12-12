{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedGridCoherence where

-- The incoming arrow at a cell and the outgoing arrow at its source
-- are the same actual indexed differential, in specified coordinates.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ; injSuc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionCoordinateArrows as Arrows
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionIntegralModules as Integral
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedBoundaryCoordinates as Edge

Index : Type
Index = ℕ × ℕ

index-set : isSet Index
index-set = isSet× isSetℕ isSetℕ

module At (B : Type) (F : B → Type) (D s a b : ℕ)
  (pages : suc s ≤ guard D)
  (target-total : (a + suc (suc s)) + b ≤ guard D)
  (source-total : a + (b + suc s) ≤ guard D) where
  module P = Finite.At B F D
  module Target = P.Step s (a + suc (suc s)) b pages target-total
  module Source = P.Step s a (b + suc s) pages source-total

  private
    x : Index
    x = Coordinates.a Target.next-position , suc (Coordinates.k Target.next-position)

    y : Index
    y = suc (s + Coordinates.a Source.next-position) , Coordinates.k Source.next-position

    source-coordinate₁ = Coordinates.incoming Target.next-position a refl
    source-coordinate₂ = Coordinates.center Source.next-position
    target-coordinate₁ = Coordinates.center Target.next-position
    target-coordinate₂ = Coordinates.outgoing Source.next-position b refl

    same-arrow : x ≡ y
    same-arrow i = Coordinates.a-unique source-coordinate₁ source-coordinate₂ i ,
      injSuc (Coordinates.k-unique source-coordinate₁ source-coordinate₂) i

    coordinates : ∀ {p q} (c : Coordinates (offset D) s p q)
      → (Coordinates.stage-index D s p q , Coordinates.loop-index D s p q)
        ≡ (Coordinates.a c , Coordinates.k c)
    coordinates c i = Edge.selected-a c i , Edge.selected-k c i

    source-index : Index → Index
    source-index (u , v) = u , suc v

    target-index : Index → Index
    target-index (u , v) = suc (s + u) , v

  module A = Arrows.Over {R = Integral.ℤRing} {I = Index} {K = Index} index-set (λ z → P.S.E s (fst z) (snd z))
    source-index target-index (λ z → P.S.differential s (fst z) (snd z))
    (Coordinates.stage-index D s a (b + suc s) , Coordinates.loop-index D s a (b + suc s))
    (Coordinates.stage-index D s (a + suc (suc s)) b , Coordinates.loop-index D s (a + suc (suc s)) b)

  incoming-is-source-outgoing : (v : fst (P.page s a (b + suc s)))
    → fst (LinearIso.backward Target.center-coordinate)
        (fst (Window.up Target.native)
          (fst (LinearIso.forward (P.coordinate source-coordinate₁)) v))
      ≡ fst (LinearIso.backward (P.coordinate target-coordinate₂))
        (fst (Window.down Source.native)
          (fst (LinearIso.forward Source.center-coordinate) v))
  incoming-is-source-outgoing v = cong (λ f → fst f v)
    (A.independent x y same-arrow
      (coordinates source-coordinate₁) (coordinates target-coordinate₁)
      (coordinates source-coordinate₂) (coordinates target-coordinate₂))
