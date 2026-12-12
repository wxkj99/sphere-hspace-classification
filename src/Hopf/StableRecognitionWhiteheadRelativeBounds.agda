{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadRelativeBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv using (fiber)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc; +-comm)
open import Cubical.Data.Unit using (Unit; tt)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; _⋀∙→refl_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected
  using (isConnected; isConnectedFun; isConnectedFunCancel';
    isConnected→isConnectedFun; isConnectedSubtr)
import Hopf.BoundedKunnethConnectivity as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionSmashConnectivity as Smash

-- Connectivity of an actual fiber follows by cancellation against the
-- map to Unit.  The map itself need satisfy no additional hypothesis.
fiber-connected : {X Y : Type} (n : ℕ) (f : X → Y)
  → isConnected n X → isConnected (suc n) Y
  → (y : Y) → isConnected n (fiber f y)
fiber-connected n f cX cY = isConnectedFunCancel' f (λ _ → tt) n
  (isConnected→isConnectedFun (suc n) cY)
  (isConnected→isConnectedFun n cX)

smash-function-connected : (n m : ℕ) (X B Y : Pointed₀)
  (f : typ (X ⋀∙ B) → typ (X ⋀∙ Y))
  → isConnected (suc n) (typ X)
  → isConnected (suc m) (typ B)
  → isConnected (suc (suc m)) (typ Y)
  → (y : typ (X ⋀∙ Y)) → isConnected (suc (n + m)) (fiber f y)
smash-function-connected n m X B Y f cX cB cY =
  fiber-connected (suc (n + m)) f
    (Smash.smash-connected n m X B cX cB)
    (subst (λ k → isConnected k (typ (X ⋀∙ Y)))
      (cong suc (+-suc n m)) (Smash.smash-connected n (suc m) X Y cX cY))

smash-row-connected : (n m : ℕ) (X B Y : Pointed₀) (j : B →∙ Y)
  → isConnected (suc n) (typ X)
  → isConnected (suc m) (typ B)
  → isConnected (suc (suc m)) (typ Y)
  → isConnected (suc (n + m)) (typ (fiber∙ (idfun∙ X ⋀→∙ j)))
smash-row-connected n m X B Y j cX cB cY =
  smash-function-connected n m X B Y (fst (idfun∙ X ⋀→∙ j))
    cX cB cY (pt (X ⋀∙ Y))

module Adjacent (Y₁ Y₂ Y₃ : Pointed₀) (u v : ℕ) where
  a b c : ℕ
  a = suc u
  b = suc v
  c = a + b
  module L = Layers.At Y₁ a
  module R = Layers.At Y₂ b
  module T = Layers.At Y₃ c
  module Left = Tower.At Y₁
  module Right = Tower.At Y₂

  LeftLayer RightLayer TargetLayer : Pointed₀
  LeftLayer = L.Layer , L.layer-point
  RightLayer = R.Layer , R.layer-point
  TargetLayer = T.Layer , T.layer-point

  Domain Codomain : Pointed₀
  Domain = LeftLayer ⋀∙ RightLayer
  Codomain = Ω TargetLayer

  domain-connected : isConnected (suc (u + v)) (typ Domain)
  domain-connected = Smash.smash-connected u v LeftLayer RightLayer
    L.layer-connected R.layer-connected

  codomain-truncated : isOfHLevel (2 + (u + v)) (typ Codomain)
  codomain-truncated = subst (λ k → isOfHLevel k (typ Codomain))
    (cong suc (+-suc u v))
    (isOfHLevelPath' c T.layer-truncated T.layer-point T.layer-point)

  -- This applies to adjacent layers.  For a long layer the target has
  -- a larger truncation bound, so this Set conclusion cannot be reused.
  pairing-maps-set : isSet (Domain →∙ Codomain)
  pairing-maps-set = Mapping.pointed-maps-truncated 2 (u + v) Domain Codomain
    domain-connected codomain-truncated

  layer-down : RightLayer →∙ Right.space∙ b
  layer-down = (λ z → Right.transition b (fst z)) , refl

  layer-row-connected : isConnected (suc (a + v))
    (typ (fiber∙ (idfun∙ (Left.space∙ a) ⋀→∙ layer-down)))
  layer-row-connected = smash-row-connected a v (Left.space∙ a) RightLayer
    (Right.space∙ b) layer-down (Left.connected a) R.layer-connected (Right.connected b)

  upper-connected-at-b : isConnected b (typ (Right.space∙ (suc b)))
  upper-connected-at-b = isConnectedSubtr b 2 (Right.connected (suc b))

  tower-row-connected : isConnected (suc (a + v))
    (typ (fiber∙ (idfun∙ (Left.space∙ a) ⋀→∙ Right.transition∙ b)))
  tower-row-connected = smash-row-connected a v (Left.space∙ a)
    (Right.space∙ (suc b)) (Right.space∙ b) (Right.transition∙ b)
    (Left.connected a) upper-connected-at-b (Right.connected b)

  -- These versions are the literal strict-smash rows used in the
  -- source construction; no equality with the general smash map is
  -- silently substituted when applying the connectivity bound.
  strict-layer-arrow : (Left.space∙ a ⋀∙ RightLayer)
    →∙ (Left.space∙ a ⋀∙ Right.space∙ b)
  strict-layer-arrow = idfun (typ (Left.space∙ a)) ⋀∙→refl fst layer-down

  strict-layer-row : Pointed₀
  strict-layer-row = fiber∙ strict-layer-arrow

  strict-layer-row-connected : isConnected (suc (a + v)) (typ strict-layer-row)
  strict-layer-row-connected = smash-function-connected a v
    (Left.space∙ a) RightLayer (Right.space∙ b)
    (fst strict-layer-arrow)
    (Left.connected a) R.layer-connected (Right.connected b) _

  strict-tower-arrow : (Left.space∙ a ⋀∙ Right.space∙ (suc b))
    →∙ (Left.space∙ a ⋀∙ Right.space∙ b)
  strict-tower-arrow = idfun (typ (Left.space∙ a)) ⋀∙→refl Right.transition b

  strict-tower-row : Pointed₀
  strict-tower-row = fiber∙ strict-tower-arrow

  strict-tower-row-connected : isConnected (suc (a + v)) (typ strict-tower-row)
  strict-tower-row-connected = smash-function-connected a v
    (Left.space∙ a) (Right.space∙ (suc b)) (Right.space∙ b)
    (fst strict-tower-arrow)
    (Left.connected a) upper-connected-at-b (Right.connected b) _
