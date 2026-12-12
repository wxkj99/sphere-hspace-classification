{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadShiftedRowComparison where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; _+_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowBasicNaturality as Basic
import Hopf.StableRecognitionPointedRowHomotopy as Row
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper
import Hopf.StableRecognitionWhiteheadLongUpperComparisons as Comparisons
import Hopf.StableRecognitionWhiteheadLongLifting as Long

-- The common upper corner's two row maps are compared with the
-- actual shifted product corners, keeping their transition faces and
-- the explicit target-stage transport together.
module At (A : Type) (M N a b t : ℕ) where
  module C = Cube.At A M N a b t
  module U = Upper.At A M N a b t
  module Q = Comparisons.At A M N a b t
  module CL = Cube.At A M N (t + a) b t
  module CR = Cube.At A M N a (t + b) t

  down : (h : ℕ) → C.P.Target.space∙ (t + h) →∙ C.P.Target.space∙ h
  down h = Long.At.strict-down C.U.Domain C.Z h t

  left-original : Square.PointedSquare C.U.Domain C.V.Domain U.upper-space C.C₁
  left-original = Basic.square C.av U.r U.μ₁₁ C.μ₁₀ U.e₁₁v

  right-original : Square.PointedSquare C.U.Domain C.W.Domain U.upper-space C.C₁
  right-original = Basic.square C.bh U.r U.μ₁₁ C.μ₀₁ U.e₁₁h

  left-row : (h : ℕ) → Q.Corner C.V.Domain C.av C.V.ordinary h
    → fiber∙ C.av →∙ fiber∙ (down h)
  left-row h corner = Square.On.row-map (Basic.square C.av (down h)
    (Q.Corner.upper corner) (Q.Corner.lower corner) (Q.Corner.face corner))

  right-row : (h : ℕ) → Q.Corner C.W.Domain C.bh C.W.ordinary h
    → fiber∙ C.bh →∙ fiber∙ (down h)
  right-row h corner = Square.On.row-map (Basic.square C.bh (down h)
    (Q.Corner.upper corner) (Q.Corner.lower corner) (Q.Corner.face corner))

  private
    module L = Row.At C.av U.r U.μ₁₁ Q.Left.upper C.μ₁₀ Q.Left.lower
      U.e₁₁v Q.Left.face Q.left-upper Q.left-lower Q.left-upper-face
    module R = Row.At C.bh U.r U.μ₁₁ Q.Right.upper C.μ₀₁ Q.Right.lower
      U.e₁₁h Q.Right.face Q.right-upper Q.right-lower Q.right-upper-face

  left-common : Square.On.row-map left-original ≡ left-row (t + C.c) Q.left
  left-common = L.row-path

  right-common : Square.On.row-map right-original ≡ right-row (t + C.c) Q.right
  right-common = R.row-path

  left-transport : left-row (t + C.c) Q.left
    ≡ subst (λ h → fiber∙ C.av →∙ fiber∙ (down h)) C.left-degree
      (left-row ((t + a) + b) Q.left-shifted)
  left-transport = sym (fromPathP (λ i → left-row (C.left-degree i)
    (subst-filler (Q.Corner C.V.Domain C.av C.V.ordinary) C.left-degree Q.left-shifted i)))

  right-transport : right-row (t + C.c) Q.right
    ≡ subst (λ h → fiber∙ C.bh →∙ fiber∙ (down h)) C.right-degree
      (right-row (a + (t + b)) Q.right-shifted)
  right-transport = sym (fromPathP (λ i → right-row (C.right-degree i)
    (subst-filler (Q.Corner C.W.Domain C.bh C.W.ordinary) C.right-degree Q.right-shifted i)))

  left : Square.On.row-map left-original
    ≡ subst (λ h → fiber∙ C.av →∙ fiber∙ (down h)) C.left-degree CL.Actual.lower-map
  left = left-common ∙ left-transport

  right-shifted : Square.PointedSquare CR.V.Domain CR.P.Domain CR.C₁ CR.C₀
  right-shifted = Basic.square CR.α CR.s CR.μ₁₀ CR.μ₀₀ CR.e₁₀

  right : Square.On.row-map right-original
    ≡ subst (λ h → fiber∙ C.bh →∙ fiber∙ (down h)) C.right-degree
      (Square.On.row-map right-shifted)
  right = right-common ∙ right-transport
