{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadShiftedArmProducts where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadSectionBoundaryProduct as Boundary
import Hopf.StableRecognitionWhiteheadSectionShiftedOneFiber as Shifted
import Hopf.StableRecognitionSmashIntegralPairing as Integral
import Hopf.StableRecognitionSmashPairingTargetTransport as Transport

-- The original two arm products have precisely the products of the
-- shifted low maps, with the same specified target-stage transports.
-- This is an equality in the actual integral homotopy groups.
module At (B : Type) (F : B → Type) (M N w v u : ℕ)
  (range : 3 ≤ suc w + suc v) (n m : ℕ) where
  private
    a = suc w
    b = suc v
    t = suc u
  module X = Sections.Layer B F M a t
  module Y = Sections.Layer B F N b t
  module P = Boundary.At B F M N a v u range n m
  module S = Shifted.At B F M N w v u range

  module Left = Integral.At (Πᵘ∙ B X.upper) Y.layer
    (S.target-at ((t + a) + b)) S.shifted-left n m
  module Right = Integral.At X.layer (Πᵘ∙ B Y.upper)
    (S.target-at (a + (t + b))) S.shifted-right n m

  private
    module LT = Transport.At.Ordinary (Πᵘ∙ B X.upper) Y.layer S.target-at n m
    module RT = Transport.At.Ordinary X.layer (Πᵘ∙ B Y.upper) S.target-at n m

  left-coordinate : LinearIso
    (Integral.π-module (S.target-at ((t + a) + b)) Left.degree)
    (Integral.π-module S.Target P.Left.degree)
  left-coordinate = LT.target-coordinate S.left-degree

  right-coordinate : LinearIso
    (Integral.π-module (S.target-at (a + (t + b))) Right.degree)
    (Integral.π-module S.Target P.Right.degree)
  right-coordinate = RT.target-coordinate S.right-degree

  left : (x : fst (Integral.π-module (Πᵘ∙ B X.upper) n))
    (y : fst (Integral.π-module Y.layer m))
    → P.Left.product x y ≡ fst (LinearIso.forward left-coordinate) (Left.product x y)
  left x y = cong (λ h → Integral.At.product (Πᵘ∙ B X.upper) Y.layer S.Target h n m x y) S.left
    ∙ LT.product S.left-degree S.shifted-left x y

  right : (x : fst (Integral.π-module X.layer n))
    (y : fst (Integral.π-module (Πᵘ∙ B Y.upper) m))
    → P.Right.product x y ≡ fst (LinearIso.forward right-coordinate) (Right.product x y)
  right x y = cong (λ h → Integral.At.product X.layer (Πᵘ∙ B Y.upper) S.Target h n m x y) S.right
    ∙ RT.product S.right-degree S.shifted-right x y
