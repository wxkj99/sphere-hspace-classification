{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedInitialPairingInputs where

-- The page-zero source middle coordinates are actual path-iso(refl),
-- and are normalized by its proved computation law.  The nontrivial
-- product stage/degree carry remains in the target formula.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionDerivedTowerPages as Tower
import Hopf.StableRecognitionDerivedInitialProduct as Initial
import Hopf.StableRecognitionDerivedInitialPairingCoordinates as Coordinates
import Hopf.StableRecognitionDerivedPairingIndices as Indices

module At (B : Type) (F : B → Type) (M N a b k l w v : ℕ)
  (left-stage : suc w ≡ a) (right-stage : suc v ≡ b) where
  private
    c = a + b + zero
    m = k + l + zero + 3
    degree = suc (height (suc (suc k)) l)
    module W = Tower.Sections B F M
    module V = Tower.Sections B F N
    module T = Tower.Sections B F (M + N)
    module P = Initial.At B F M N a b k l w v left-stage right-stage
    module C = Coordinates.At B F M N a b k l w v left-stage right-stage

  target-coordinate : LinearIso (T.E zero (a + b) degree) (T.E zero c m)
  target-coordinate = path-iso (cong₂ (T.E zero)
    (Indices.product-stage zero a b) (Indices.product-degree zero k l))

  left-value : (x : fst (W.E zero a k)) → fst (LinearIso.forward C.left-coordinate) x ≡ x
  left-value x = cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (W.E zero a k))

  right-value : (y : fst (V.E zero b l)) → fst (LinearIso.forward C.right-coordinate) y ≡ y
  right-value y = cong (λ e → fst (LinearIso.forward e) y) (path-iso-refl (V.E zero b l))

  target-value : (z : fst (T.E zero (a + b) degree))
    → fst (LinearIso.forward C.target-coordinate) z ≡ fst (LinearIso.forward target-coordinate) z
  target-value z = cong (λ e → fst (LinearIso.backward e) (fst (LinearIso.forward target-coordinate) z))
    (path-iso-refl (T.E zero c m))

  value : (x : fst (W.E zero a k)) (y : fst (V.E zero b l))
    → Bilinear.value P.product x y
      ≡ fst (LinearIso.forward target-coordinate) (Bilinear.value C.selected-adjacent x y)
  value x y = C.value x y
    ∙ target-value (Bilinear.value C.selected-adjacent
      (fst (LinearIso.forward C.left-coordinate) x) (fst (LinearIso.forward C.right-coordinate) y))
    ∙ cong (fst (LinearIso.forward target-coordinate))
      (cong₂ (Bilinear.value C.selected-adjacent) (left-value x) (right-value y))
