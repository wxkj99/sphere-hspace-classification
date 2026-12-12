{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadLongSectionPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Homotopy.Loopspace using (Ω)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLongLifting as Long
import Hopf.StableRecognitionDependentFiberPairing as Dependent
import Hopf.StableRecognitionWhiteheadLongRelativePairing as Relative

module Layer (B : Type) (F : B → Type) (M a t : ℕ) where
  upper lower-stage : B → Pointed₀
  upper z = Tower.At.space∙ (Mapping.Mapping (F z) M) (t + a)
  lower-stage z = Tower.At.space∙ (Mapping.Mapping (F z) M) a

  transition : (z : B) → upper z →∙ lower-stage z
  transition z = Long.At.strict-down (Mapping.Mapping (F z) M)
    (Mapping.Mapping (F z) M) a t

  private
    module D = Dependent.Map B upper lower-stage transition

  section-transition : Πᵘ∙ B upper →∙ Πᵘ∙ B lower-stage
  section-transition = D.sections

  layer : Pointed₀
  layer = fiber∙ section-transition

  pointwise : layer ≃∙ Πᵘ∙ B (λ z → fiber∙ (transition z))
  pointwise = D.pointwise

module At (B : Type) (F : B → Type) (M N a b t : ℕ) where
  private
    module X = Layer B F M a t
    module Y = Layer B F N b t
    module Z = Layer B F (M + N) (a + b) t

  left-layer right-layer target-layer : Pointed₀
  left-layer = X.layer
  right-layer = Y.layer
  target-layer = Z.layer

  pointwise-pairing : (z : B)
    → fiber∙ (X.transition z) ⋀∙ fiber∙ (Y.transition z)
      →∙ Ω (fiber∙ (Z.transition z))
  pointwise-pairing z = Relative.At.relative-pairing (F z) M N a b t

  private
    module D = Dependent.Pairing B X.upper X.lower-stage Y.upper Y.lower-stage
      Z.upper Z.lower-stage X.transition Y.transition Z.transition pointwise-pairing

  -- A genuine pairing of the actual long section fibers.  This does
  -- not infer connectivity of sections from pointwise connectivity.
  pairing : left-layer ⋀∙ right-layer →∙ Ω target-layer
  pairing = D.pairing
