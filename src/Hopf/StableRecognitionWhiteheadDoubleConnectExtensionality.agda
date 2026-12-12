{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadDoubleConnectExtensionality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order using (_≤_; suc-≤-suc; ≤-+ʳ)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected; isConnectedPath)
import Hopf.BoundedKunnethConnectivity as Maps
import Hopf.BoundedKunnethHomotopyGroups as Connectivity
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadRowChoices as Bounds
import Hopf.StableRecognitionWhiteheadHighMapping as High
import Hopf.StableRecognitionRelativeDoubleConnectExtensionality as Ext

-- The input layers may be longer than the target layer.  This is the
-- precise form used to compare a long product restricted to a short
-- layer with the short product of the restricted inputs.
module At (Y₁ Y₂ Y₃ : Pointed₀) (w v u z : ℕ)
  (length-bound : suc z ≤ suc u) where
  a b long short c n m : ℕ
  a = suc w
  b = suc v
  long = suc u
  short = suc z
  c = a + b
  n = short + a
  m = short + b

  module W₁ = Tower.At Y₁
  module W₂ = Tower.At Y₂
  module L₁ = Long.At Y₁ Y₁
  module L₂ = Long.At Y₂ Y₂
  module R = Bounds.LayerBounds Y₂ b long
  module T = Bounds.LayerBounds Y₃ c short
  module H₁ = High.Right Y₁ Y₂ Y₃ a v z
  module H₂ = High.Left Y₁ Y₂ Y₃ w b z

  connected-left : isConnected (suc n) (typ (W₁.space∙ (long + a)))
  connected-left = Connectivity.weaken (suc-≤-suc (≤-+ʳ length-bound))
    (W₁.connected (long + a))

  connected-right : isConnected (suc m) (typ (W₂.space∙ (long + b)))
  connected-right = Connectivity.weaken (suc-≤-suc (≤-+ʳ length-bound))
    (W₂.connected (long + b))

  private
    target-left : isOfHLevel (suc (n + v)) (typ T.L.Layer)
    target-left = subst (λ k → isOfHLevel k (typ T.L.Layer))
      (sym H₁.degree) T.truncated

    target-right : isOfHLevel (suc (m + w)) (typ T.L.Layer)
    target-right = subst (λ k → isOfHLevel k (typ T.L.Layer))
      (sym (cong suc (+-comm m w) ∙ H₂.degree)) T.truncated

  truncated-left : isOfHLevel n (R.L.Layer →∙ Ω T.L.Layer)
  truncated-left = Maps.pointed-maps-truncated n v R.L.Layer (Ω T.L.Layer)
    R.connected (isOfHLevelPath' (n + v) target-left _ _)

  truncated-right : isOfHLevel m (Ω (W₁.space∙ a) →∙ Ω T.L.Layer)
  truncated-right = Maps.pointed-maps-truncated m w (Ω (W₁.space∙ a)) (Ω T.L.Layer)
    (isConnectedPath a (W₁.connected a) _ _)
    (isOfHLevelPath' (m + w) target-right _ _)

  module E = Ext.At (W₁.space∙ (long + a)) (typ (W₁.space∙ a))
    (fst (L₁.strict-down a long))
    (W₂.space∙ (long + b)) (typ (W₂.space∙ b))
    (fst (L₂.strict-down b long)) T.L.Layer n m
    connected-left truncated-left connected-right truncated-right

  open E using (maps) public
