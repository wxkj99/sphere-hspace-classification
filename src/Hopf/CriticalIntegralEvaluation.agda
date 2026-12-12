{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralEvaluation where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc; isSetℕ)
open import Cubical.Foundations.Transport using (substCommSlice)
open Cubical.Data.Nat.PlusBis using (+'≡+; +'-comm)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Loopspace using (Ω)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Hopf.LoopingAction using (τ)
import Hopf.LoopPrimitive as Primitive
import Hopf.CriticalIntegralAdjunction as Adjunction
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalEvaluationCore as S
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalBaseAuxiliary as Aux
import Hopf.CriticalBasePolynomial as Polynomial

open import Hopf.CriticalIntegralDescent public using (Descent; descents; G; input)
import Hopf.CriticalIntegralDescent as Tower
import Hopf.CriticalIntegralInput as Input
open Tower using (X; down; power-one)
private
  module Chain = Adjunction.Along X

module Chosen (D : Descent) where
  open Descent D

  open Tower.Chosen D public using (chain; descend)

  open Input.Chosen D public using (lower-input)

  module Given (top : S.H 16 (typ (Loop.Space 12))) where
    c : S.H 7 (typ (Loop.Space 3))
    c = descend top
    v : S.H 6 (typ G)
    v = τ (Loop.Space 3) 6 c
    is-primitive : Primitive.At.Primitive (Loop.Space 3) 6 v
    is-primitive = Primitive.At.suspension-primitive (Loop.Space 3) 6 c

    Value : Type
    Value = Σ[ f ∈ (S.P → typ G) ]
      ((S.pull 2 f input ≡ S.y) × (S.pull 6 f v ≡ S.yPow 3))

    Result : Type
    Result = Σ[ f ∈ (S.SuspP 10 → Integral.IntegralFiber 12) ]
      ((S.pull 12 f Integral.integral-input ≡ Polynomial.input)
       × (S.pull 16 f top ≡ Polynomial.psi-output))

    opaque
      finish : Value → Result
      finish (f , bottom-value , secondary-value) = Chain.lift 10 chain f ,
        (Chain.evaluation 10 2 chain f (Loop.bottom 12)
          ∙ cong (S.σ 10 2) (cong (S.pull 2 f) lower-input ∙ bottom-value ∙ sym power-one)) ,
        (Chain.evaluation 10 6 chain f top
          ∙ cong (S.σ 10 6) (cong (S.pull 6 f) (Adjunction.pull-id 6 v) ∙ secondary-value))

  module Value (h : Integral.Null) (p : Aux.Psi.Extension) where
    top : S.H 16 (typ (Loop.Space 12))
    top = S.pull 16 (Integral.into h) (fst p)
    open Given top public

