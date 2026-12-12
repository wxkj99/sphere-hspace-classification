{-# OPTIONS --lossy-unification #-}
module Hopf.Secondary where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as Empty
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalDetection as Detection
import Hopf.CriticalBaseDetection as Base
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalHeightDetection as Height
import Hopf.CriticalHeightEvaluation as Evaluation
import Hopf.CriticalGeometryInputs as Geometry
import Hopf.LowValuesGeometry as Low
import Hopf.Algebra as Algebra
open Core public hiding (module Critical; CriticalValue)

private
  base-detection : Detection.At.Observation 2 ≤-refl
  base-detection = Base.detect (Integral.psi-value Geometry.bockstein Geometry.primitive-value)
    Geometry.base-comparison Geometry.base-primary-remainder Geometry.base-normalization

  height-step : (j : ℕ) (large : 2 ≤ j) → ((t : ℕ) → Core.CriticalValue j t large)
    → Detection.At.Observation (suc j) (Height.At.next-large j large)
  height-step j large = Height.At.detect j large
    (Calculation.value
      (Geometry.height-comparison j large (Algebra.right-exact (suc j) (suc-≤-suc large))
        (Low.low-values j) (Low.low-values (suc j)))
      (Geometry.height-polynomial-pairing j large))
    (Geometry.height-normalization j large (Low.low-values (suc j)))
    where
    module Calculation = Evaluation.At.WithCertificate j large (Geometry.six-state-adem j large)

-- The former single geometric hole is now consumed by an actual base
-- construction and height induction. All remaining mathematical inputs
-- are stated individually in CriticalGeometryInputs; the lift and map
-- existence, actual fiber matrices, and suspension transfer are proved.
-- The six-state Adem certificate remains one of those explicit inputs.
critical-detection : (j : ℕ) (j≥2 : 2 ≤ j) → Detection.At.Observation j j≥2
critical-detection zero large = Empty.rec (¬-<-zero (≤-trans ≤-sucℕ large))
critical-detection (suc zero) large = Empty.rec (¬-<-zero (pred-≤-pred large))
critical-detection (suc (suc zero)) large = subst (Detection.At.Observation 2) (isProp≤ ≤-refl large) base-detection
critical-detection (suc (suc (suc j))) large = subst (Detection.At.Observation (suc k))
  (isProp≤ (Height.At.next-large k previous-bound) large)
  (height-step k previous-bound (Detection.At.all-values k previous-bound (critical-detection (suc (suc j)) previous-bound)))
  where
  k = suc (suc j)
  previous-bound : 2 ≤ k
  previous-bound = suc-≤-suc (suc-≤-suc zero-≤)

module C₁ (j s₀ : ℕ) (j≥2 : 2 ≤ j) where
  open Core.Critical j s₀ j≥2 public using (h; m; input; output; CriticalValue)

  C : CriticalValue
  C = Detection.At.all-values j j≥2 (critical-detection j j≥2) s₀

open C₁ public using (C)
