{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralPrimitiveAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (pullH)
open import Hopf.ActionLaws using (zeroH)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalIntegralSplitting as Split
import Hopf.CriticalIntegralCoproduct as Coproduct
import Hopf.CriticalIntegralFiberInclusion as Inclusion
import Hopf.CriticalIntegralRestriction as Restriction
import Hopf.CriticalIntegralDescent as Tower
import Hopf.CriticalIntegralEvaluation as Evaluation
import Hopf.CriticalPrimitiveTransport as Transport
import Hopf.CriticalPrimitiveFiberCoordinates as FiberValue

private
  opaque
    value-normalized : Inclusion.value ≡ FiberValue.fiber-value
    value-normalized = refl

module Chosen (point : Split.FirstPoint) (null : Split.LoopNull) where
  module C = Split.Chosen point null
  module M = Coproduct.Chosen point null
  module T = Transport.At (typ Split.G) C.equivalence M.multiply
  module A = T.Apply M.bottom-primitive M.middle-coproduct M.last-primitive

  module Fiber
    (bottom : pullH 2 Inclusion.fiber C.x ≡ zeroH 2)
    (middle : pullH 4 Inclusion.fiber C.a
      ≡ ST.∣ fst {A = Core.K 4} {B = λ _ → Core.K 5} ∣₂)
    (last : pullH 5 Inclusion.fiber C.b
      ≡ ST.∣ snd {A = Core.K 4} {B = λ _ → Core.K 5} ∣₂) where
    module F = A.Fiber Inclusion.fiber bottom middle last

    module Descended (D : Tower.Descent) (strong : Restriction.Strong D)
      (h : Integral.Null) (p : Aux.Psi.Extension) where
      module V = Evaluation.Chosen.Value D h p
      module R = Restriction.Chosen.Value D strong h p

      private
        opaque
          same-class : R.v ≡ V.v
          same-class = refl
          prim : T.Primitive V.v
          prim = M.R.opposite-primitive 6 V.v V.is-primitive
          restricted : pullH 6 Inclusion.fiber V.v ≡ FiberValue.fiber-value
          restricted = cong (pullH 6 Inclusion.fiber) (sym same-class)
            ∙ R.restriction ∙ value-normalized

      opaque
        value : V.Value
        value = T.section ,
          (cong (pullH 2 T.section) (sym C.bottom-coordinate) ∙ T.section-bottom) ,
          F.section-from-fiber V.v prim restricted

        result : V.Result
        result = V.finish value
