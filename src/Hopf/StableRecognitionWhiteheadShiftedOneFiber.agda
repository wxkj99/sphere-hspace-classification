{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadShiftedOneFiber where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionWhiteheadArmFactorization as Arms
import Hopf.StableRecognitionWhiteheadShiftedRowComparison as Rows
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionSmashFiberStrength as Strength
import Hopf.StableRecognitionPointedFiberSquare as Square

precompose-subst : {h h' : ℕ} (Y : ℕ → Pointed₀) (X Z : Pointed₀)
  (p : h ≡ h') (f : X →∙ Y h) (g : Z →∙ X)
  → subst (λ k → X →∙ Y k) p f ∘∙ g
    ≡ subst (λ k → Z →∙ Y k) p (f ∘∙ g)
precompose-subst Y X Z p f g = sym (fromPathP
  (λ i → subst-filler (λ k → X →∙ Y k) p f i ∘∙ g))

-- These are the ACTUAL one-fiber arms of the original two-arm
-- boundary formula.  The common μ₁₁ and its two faces are changed
-- together, then the explicitly shifted target degree is transported.
module At (A : Type) (M N w v u : ℕ) (range : 3 ≤ suc w + suc v) where
  a b t : ℕ
  a = suc w
  b = suc v
  t = suc u

  module P = Arms.At A M N a v u range
  module R = Rows.At A M N a b t
  module L = Low.At A M N (t + a) v u
  module Q = Low.Second A M N w (t + b) u
  private
    module SL = Strength.Right (R.C.P.Left.space∙ (t + a))
      (R.C.P.Right.space∙ (t + b)) (typ (R.C.P.Right.space∙ b)) (fst R.C.j)
    module SR = Strength.Left (R.C.P.Left.space∙ (t + a))
      (R.C.P.Right.space∙ (t + b)) (typ (R.C.P.Left.space∙ a)) (fst R.C.i)

  left : P.left-one
    ≡ subst (λ h → P.left-high ⋀∙ P.right-layer →∙ fiber∙ (R.down h))
      R.C.left-degree L.low
  left = cong (_∘∙ SL.map) R.left
    ∙ precompose-subst (λ h → fiber∙ (R.down h)) (fiber∙ R.C.av)
      (P.left-high ⋀∙ P.right-layer) R.C.left-degree R.CL.Actual.lower-map SL.map

  right : P.right-one
    ≡ subst (λ h → P.left-layer ⋀∙ P.right-high →∙ fiber∙ (R.down h))
      R.C.right-degree Q.low
  right = cong (_∘∙ SR.map) R.right
    ∙ precompose-subst (λ h → fiber∙ (R.down h)) (fiber∙ R.C.bh)
      (P.left-layer ⋀∙ P.right-high) R.C.right-degree
      (Square.On.row-map R.right-shifted) SR.map
