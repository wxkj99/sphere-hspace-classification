{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadDoubleConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadOneFiberConnect as OneConnect
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionSmashLoopFirstNaturality as Natural

-- This formula is for the explicitly named one-sided construction.
-- Applying it to the original two-fiber product still requires the
-- full comparison theorem.  No such comparison is assumed here.
module At (A : Type) (M N a v u : ℕ) where
  private
    b = suc v
    t = suc u
    module C = Cube.At A M N a b t
    module L = Low.At A M N a v u
    module P = Relative.First A M N a v u
    module R = OneConnect.Right A M N a v u

  X Y : Pointed₀
  X = C.P.Left.space∙ a
  Y = C.P.Right.space∙ b

  second-loop : X ⋀∙ Ω Y →∙ Ω C.C₀
  second-loop = Second.At.loop-second X Y C.C₀ C.μ₀₀

  double-loop : Ω X ⋀∙ Ω Y →∙ Ω (Ω C.C₀)
  double-loop = First.At.loop-first X (Ω Y) (Ω C.C₀) second-loop

  double-connect : P.pairing ∘∙ (P.connect ⋀→∙ R.connect)
    ≡ Ω→ R.target-connect ∘∙ double-loop
  double-connect =
    ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) (λ _ _ → refl)
    ∙ cong (_∘∙ (idfun∙ (Ω X) ⋀→∙ R.connect)) P.connect-input
    ∙ Natural.Right.natural X L.Layer (Ω Y) L.Target L.low R.connect
        C.TargetLayer.homogeneous
    ∙ cong (First.At.loop-first X (Ω Y) L.Target) R.connect-input
    ∙ sym (Natural.Post.natural X (Ω Y) (Ω C.C₀) L.Target
        second-loop R.target-connect C.TargetLayer.homogeneous)
