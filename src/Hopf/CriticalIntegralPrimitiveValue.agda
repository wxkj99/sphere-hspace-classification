{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralPrimitiveValue where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBasePolynomial as Polynomial
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalIntegralDescent as Tower
import Hopf.CriticalIntegralEvaluation as Evaluation
import Hopf.CriticalIntegralSplitting as Split
import Hopf.CriticalIntegralSplittingFiber as FiberCoordinates
import Hopf.CriticalIntegralRestriction as Restriction
import Hopf.CriticalIntegralPrimitiveAssembly as Assembly

Witness : Integral.Null → Aux.Psi.Extension → Type
Witness h p = Σ[ f ∈ (Core.SuspP 10 → Integral.IntegralFiber 12) ]
  ((Core.pull 12 f Integral.integral-input ≡ Polynomial.input)
   × (Core.pull 16 f (Core.pull 16 (Integral.into h) (fst p)) ≡ Polynomial.psi-output))

opaque
  chosen-result : (point : Split.FirstPoint) (null : Split.LoopNull)
    (D : Tower.Descent) (strong : Restriction.Strong D)
    (h : Integral.Null) (p : Aux.Psi.Extension)
    → Witness h p
  chosen-result point null D strong h p =
    Assembly.Chosen.Fiber.Descended.result point null
      (FiberCoordinates.Chosen.bottom point null)
      (FiberCoordinates.Chosen.middle point null)
      (FiberCoordinates.Chosen.last point null) D strong h p

-- All finite choices are eliminated into the original truncated
-- witness. Both equations concern the same ten-fold adjoint map.
primitive-value : Integral.PrimitiveValue
primitive-value beta h p = PT.rec2
  {A = Split.FirstPoint × Split.LoopNull} {B = Σ Tower.Descent Restriction.Strong}
  {P = PT.∥ Witness h p ∥₁} PT.squash₁ choose Split.choices Restriction.descents
  where
  choose : (Split.FirstPoint × Split.LoopNull)
    → Σ Tower.Descent Restriction.Strong → PT.∥ Witness h p ∥₁
  choose (point , null) (D , strong) = PT.∣ chosen-result point null D strong h p ∣₁
