{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelWhiteheadTargetProjection where

-- Actual finite Whitehead instance of the chosen-row first projection.
-- All maps, H, cube and row-square are the existing long pairing's
-- specified ones.  No target Face, connectivity choice or altered
-- multiplication is supplied by the caller.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionWhiteheadLongPairingCube as Pairing
import Hopf.StableRecognitionWhiteheadRowChoices as Choices
import Hopf.StableRecognitionBorelTargetRowProjection as Projection

module At (A : Type) (M N a b u : ℕ) where
  private
    t = suc u
    module P = Pairing.At A M N a b t
    module C = Choices.LongRows
      (Mapping.Mapping A M) (Mapping.Mapping A N) (Mapping.Mapping A (M + N)) a b u
    module F = Projection.Faces P.av P.bh P.α P.β P.μ₁₀ P.μ₀₁ P.μ₀₀ P.s P.δ P.e₁₀ P.e₀₁
    module R = F.Completed P.H P.cube P.TargetLayer.homogeneous
    module Bound = R.WithBounds (t + (a + b)) C.row-connected C.Target.truncated

  first : (z : typ P.U.Domain) (p : fst P.av z ≡ pt P.V.Domain)
    → cong fst (λ i → fst (P.Actual.row-square i) (z , p))
      ≡ (λ i → fst (P.H i) z)
  first = Bound.first
