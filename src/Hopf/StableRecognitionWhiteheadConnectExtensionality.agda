{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadConnectExtensionality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Homotopy.Connected using (isConnected)
import Hopf.BoundedKunnethConnectivity as Maps
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionWhiteheadRowChoices as Bounds
import Hopf.StableRecognitionWhiteheadHighMapping as High
import Hopf.StableRecognitionRelativeConnectExtensionality as Ext

-- Every bound in the injectivity criterion is supplied by the actual
-- Whitehead covers and actual long layers.  These are pointwise data
-- uniform in the mapping family; sections need no connectivity bound.
module At (Y₁ Y₂ Y₃ : Pointed₀) (a v u : ℕ) where
  b t c n : ℕ
  b = suc v
  t = suc u
  c = a + b
  n = t + a

  module H = High.Right Y₁ Y₂ Y₃ a v u
  module W = Tower.At Y₁
  module R = Bounds.LayerBounds Y₂ b t
  module T = Bounds.LayerBounds Y₃ c t
  module L = Long.At Y₁ Y₁

  arrow : H.High →∙ W.space∙ a
  arrow = L.strict-down a t

  connected : isConnected (suc n) (typ H.High)
  connected = W.connected n

  target-truncated : isOfHLevel (suc (n + v)) (typ H.Target)
  target-truncated = subst (λ k → isOfHLevel k (typ H.Target))
    (sym H.degree) T.truncated

  mapping-truncated : isOfHLevel n (H.Layer →∙ Ω H.Target)
  mapping-truncated = Maps.pointed-maps-truncated n v H.Layer (Ω H.Target)
    R.connected (isOfHLevelPath' (n + v) target-truncated _ _)

  module E = Ext.At H.High (typ (W.space∙ a)) (fst arrow) H.Layer H.Target
    n connected mapping-truncated

  open E using (maps) public
