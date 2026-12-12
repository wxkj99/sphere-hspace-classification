{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadArmFactorization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionDoubleFiberJointPointed as Joint
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Pairing
import Hopf.StableRecognitionWhiteheadLongUpperCorner as Upper
import Hopf.StableRecognitionRelativeUpperBoundary as Row
import Hopf.StableRecognitionWhiteheadUpperBoundary as Boundary
import Hopf.StableRecognitionRelativeAssemblyJoint as Assembly
import Hopf.StableRecognitionRelativeArmFactorization as Factor
import Hopf.StableRecognitionSmashFiberStrength as Strength

-- The one-fiber maps use the same μ₁₁, upper faces and chosen strength
-- as the actual two-arm formula.  No shifted-product identity is
-- assumed here.
module At (A : Type) (M N a v u : ℕ) (range : 3 ≤ a + suc v) where
  private
    b = suc v
    t = suc u
    module P = Pairing.At A M N a b t
    module C = P.C
    module U = Upper.At A M N a b t
    module G = Row.At (typ U.upper-space) (typ C.C₁) (pt U.upper-space)
      (fst U.r) C.av C.bh U.μ₁₁ C.μ₁₀ C.μ₀₁ U.e₁₁v C.H
    module B = Boundary.At A M N a v u range
    module E = Assembly.At.WithInterchange
      (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
      (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b))
      (fst C.i) (fst C.j) C.δ P.commutes-agrees
    module F = Factor.At (C.P.Left.space∙ (t + a)) (C.P.Right.space∙ (t + b))
      (typ (C.P.Left.space∙ a)) (typ (C.P.Right.space∙ b)) (fst C.i) (fst C.j)
    module R = Strength.Right (C.P.Left.space∙ (t + a))
      (C.P.Right.space∙ (t + b)) (typ (C.P.Right.space∙ b)) (fst C.j)
    module L = Strength.Left (C.P.Left.space∙ (t + a))
      (C.P.Right.space∙ (t + b)) (typ (C.P.Left.space∙ a)) (fst C.i)
    module FI = F.Into B.Target B.homogeneous

  left-high right-high left-layer right-layer Target Domain : Pointed₀
  left-high = C.P.Left.space∙ (t + a)
  right-high = C.P.Right.space∙ (t + b)
  left-layer = fiber∙ C.i
  right-layer = fiber∙ C.j
  Target = B.Target
  Domain = B.Domain

  left-inclusion : Domain →∙ left-high ⋀∙ right-layer
  left-inclusion = F.left-inclusion

  right-inclusion : Domain →∙ left-layer ⋀∙ right-high
  right-inclusion = F.right-inclusion

  left-one : left-high ⋀∙ right-layer →∙ Target
  left-one = Square.On.row-map G.left-square ∘∙ R.map

  right-one : left-layer ⋀∙ right-high →∙ Target
  right-one = Square.On.row-map G.right-square ∘∙ L.map

  private
    left-source : B.left-arm
      ≡ Square.On.row-map G.left-square ∘∙ (F.top ∘∙ P.S.map)
    left-source = →∙Homogeneous≡ B.homogeneous (funExt λ z →
      cong (λ w → fst (Square.On.row-map G.left-square) (fst w , fst (snd w)))
        (E.joint-formula (fst P.S.map z)))

    right-source : B.right-arm
      ≡ Square.On.row-map G.right-square ∘∙
        (F.side ∘∙ (Joint.map P.S.Q.square ∘∙ P.S.map))
    right-source = →∙Homogeneous≡ B.homogeneous (funExt λ z →
      cong (λ w → fst (Square.On.row-map G.right-square) (fst w , snd (snd w)))
        (E.joint-formula (fst P.S.map z)))

  left-factorization : B.left-arm ≡ left-one ∘∙ left-inclusion
  left-factorization = left-source ∙ FI.left (Square.On.row-map G.left-square)

  right-factorization : B.right-arm ≡ right-one ∘∙ right-inclusion
  right-factorization = right-source ∙ FI.right (Square.On.row-map G.right-square)
