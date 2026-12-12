{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneFiberConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadHomogeneous as Homogeneous
import Hopf.StableRecognitionSmashFiberConnect as Connect
import Hopf.StableRecognitionSmashLoopFirst as FirstLoop
import Hopf.StableRecognitionSmashLoopSecond as SecondLoop

-- Both sides retain the specified Whitehead faces and the original
-- one-fiber strength.  The equations hold before taking sections or
-- homotopy groups.
module Right (A : Type) (M N a v u : ℕ) where
  private
    b = suc v
    t = suc u
    module C = Cube.At A M N a b t
    module L = Low.At A M N a v u
    module Q = Connect.At L.Lower (C.P.Right.space∙ (t + b))
      (typ (C.P.Right.space∙ b)) (fst C.j)
      (typ C.C₁) (typ C.C₀) (pt C.C₁) (fst C.s)
      C.μ₀₁ C.μ₀₀ C.e₀₁
      (Homogeneous.tower C.Z (isHomogeneousPi (λ _ → isHomogeneousEM (M + N))) C.c)
      C.TargetLayer.homogeneous

  connect : Ω (C.P.Right.space∙ b) →∙ L.Layer
  connect = Q.F.simple

  target-connect : Ω C.C₀ →∙ L.Target
  target-connect = Q.T.simple

  connect-input : L.low ∘∙ (idfun∙ L.Lower ⋀→∙ connect)
    ≡ target-connect ∘∙ SecondLoop.At.loop-second
      L.Lower (C.P.Right.space∙ b) C.C₀ C.μ₀₀
  connect-input = Q.connect-input

module Left (A : Type) (M N w b u : ℕ) where
  private
    a = suc w
    t = suc u
    module C = Cube.At A M N a b t
    module L = Low.Second A M N w b u
    module Q = Connect.Left (C.P.Left.space∙ (t + a)) L.Lower
      (typ (C.P.Left.space∙ a)) (fst C.i)
      (typ C.C₁) (typ C.C₀) (pt C.C₁) (fst C.s)
      C.μ₁₀ C.μ₀₀ C.e₁₀
      (Homogeneous.tower C.Z (isHomogeneousPi (λ _ → isHomogeneousEM (M + N))) C.c)
      C.TargetLayer.homogeneous

  connect : Ω (C.P.Left.space∙ a) →∙ L.Layer
  connect = Q.F.simple

  target-connect : Ω C.C₀ →∙ L.Target
  target-connect = Q.T.simple

  connect-input : L.low ∘∙ (connect ⋀→∙ idfun∙ L.Lower)
    ≡ target-connect ∘∙ FirstLoop.At.loop-first
      (C.P.Left.space∙ a) L.Lower C.C₀ C.μ₀₀
  connect-input = Q.connect-input
