{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadSecondDoubleConnect where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionWhiteheadLongPairingCube as Cube
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionWhiteheadOneFiberConnect as Connect
import Hopf.StableRecognitionWhiteheadOneSidedRelative as Relative
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionSmashLoopSecondNaturality as Natural

module At (A : Type) (M N w b u : ℕ) where
  private
    a = suc w
    t = suc u
    module C = Cube.At A M N a b t
    module L = Low.Second A M N w b u
    module P = Relative.Second A M N w b u
    module R = Connect.Left A M N w b u

  X Y : Pointed₀
  X = C.P.Left.space∙ a
  Y = C.P.Right.space∙ b

  first-loop : Ω X ⋀∙ Y →∙ Ω C.C₀
  first-loop = First.At.loop-first X Y C.C₀ C.μ₀₀

  double-loop : Ω X ⋀∙ Ω Y →∙ Ω (Ω C.C₀)
  double-loop = Second.At.loop-second (Ω X) Y (Ω C.C₀) first-loop

  double-connect : P.pairing ∘∙ (R.connect ⋀→∙ P.connect)
    ≡ Ω→ R.target-connect ∘∙ double-loop
  double-connect =
    ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) (λ _ _ → refl)
    ∙ cong (_∘∙ (R.connect ⋀→∙ idfun∙ (Ω Y))) P.connect-input
    ∙ Natural.Left.natural L.Layer (Ω X) Y L.Target L.low R.connect L.homogeneous
    ∙ cong (Second.At.loop-second (Ω X) Y L.Target) R.connect-input
    ∙ sym (Natural.Post.natural (Ω X) Y (Ω C.C₀) L.Target
        first-loop R.target-connect L.homogeneous)
