{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOneSidedRelative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionWhiteheadOneFiberLow as Low
import Hopf.StableRecognitionOneSidedRelativePairing as FirstConstruction
import Hopf.StableRecognitionOneSidedRelativeSecond as SecondConstruction
import Hopf.StableRecognitionSmashLoopFirst as FirstLoop
import Hopf.StableRecognitionSmashLoopSecond as SecondLoop

-- Both alternatives are instantiated by actual Whitehead faces and
-- proved contractibility.  Their comparison to the original two-fiber
-- pairing, and the relative orientation of the second construction,
-- remain separate theorems.  The original pairing is not replaced.
module First (A : Type) (M N a v u : ℕ) where
  private
    module L = Low.At A M N a v u
    module C = FirstConstruction.At L.Upper (typ L.Lower) (fst L.arrow)
      L.Layer L.Target L.low L.contractible

  Domain Target : Pointed₀
  Domain = fiber∙ L.arrow ⋀∙ L.Layer
  Target = Ω L.Target

  pairing : Domain →∙ Target
  pairing = C.pairing

  connect : Ω L.Lower →∙ fiber∙ L.arrow
  connect = C.C.F.simple

  connect-input : pairing ∘∙ (connect ⋀→∙ idfun∙ L.Layer)
    ≡ FirstLoop.At.loop-first L.Lower L.Layer L.Target L.low
  connect-input = C.connect-input

  from-null : (L.curried-low ∘∙ L.arrow ≡ L.constant) → Domain →∙ Target
  from-null = C.from-null

  null-normalization : (q : L.curried-low ∘∙ L.arrow ≡ L.constant)
    → from-null q ≡ pairing
  null-normalization = C.null-normalization

module Second (A : Type) (M N w b u : ℕ) where
  private
    module L = Low.Second A M N w b u
    module C = SecondConstruction.At L.Upper (typ L.Lower) (fst L.arrow)
      L.Layer L.Target L.low L.contractible L.homogeneous

  Domain Target : Pointed₀
  Domain = L.Layer ⋀∙ fiber∙ L.arrow
  Target = Ω L.Target

  pairing : Domain →∙ Target
  pairing = C.pairing

  connect : Ω L.Lower →∙ fiber∙ L.arrow
  connect = C.F.C.F.simple

  connect-input : pairing ∘∙ (idfun∙ L.Layer ⋀→∙ connect)
    ≡ SecondLoop.At.loop-second L.Layer L.Lower L.Target L.low
  connect-input = C.connect-input
