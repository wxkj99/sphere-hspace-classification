{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneSidedConnectInputs where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionWhiteheadOneSidedOrientation as Orientation
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionLESBoundaryNaturality as Inverse

-- Both inputs for ONE and the same canonical relative product.
-- The second formula retains its geometric inverse at space level.
module At (A : Type) (M N w v u : ℕ) where
  module L = Low.At A M N (suc w) v u
  module R = Low.Second A M N w (suc v) u
  module P = Relative.First A M N (suc w) v u
  module Q = Relative.Second A M N w (suc v) u
  module O = Orientation.At A M N w v u

  first : P.pairing ∘∙ (P.connect ⋀→∙ idfun∙ L.Layer)
    ≡ First.At.loop-first L.Lower L.Layer L.Target L.low
  first = P.connect-input

  second : P.pairing ∘∙ (idfun∙ R.Layer ⋀→∙ Q.connect)
    ≡ Inverse.inverse-loop R.Target ∘∙ Second.At.loop-second R.Layer R.Lower R.Target R.low
  second = cong (_∘∙ (idfun∙ R.Layer ⋀→∙ Q.connect)) O.first-from-second
    ∙ ∘∙-assoc (Inverse.inverse-loop R.Target) Q.pairing (idfun∙ R.Layer ⋀→∙ Q.connect)
    ∙ cong (Inverse.inverse-loop R.Target ∘∙_) Q.connect-input
