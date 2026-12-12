{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralCoproduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ)
open import Cubical.Foundations.Equiv using (invEq; retEq; secEq)
open import Cubical.Foundations.Isomorphism using (invIso)
open import Cubical.Data.Nat using (ℕ; +-comm)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (≤-refl)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1)
open import LW.CohBase using (H; cupH; pullH; SqH; SqH-top)
open import LW.AdemAlgebra using (pull-cup; degree-loop)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.GeometricAdemExpansion using (square; square-in)
open import Hopf.LiftIndependence using (pull-comp)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalBaseIntegral as Integral
import Hopf.CriticalIntegralSplitting as Split
import Hopf.CriticalIntegralConnectivity as Connected
import Hopf.CriticalPrimitiveDegreeFour as Four
import Hopf.CriticalPrimitiveNormal as Normal
import Hopf.CriticalPrimitiveFourTransport as FourTransport
import Hopf.HopfCoproductRecognition as Recognition
import Hopf.CriticalPrimitiveCoproduct as Coproduct
import Hopf.GeometricSquareClass as SquareClass

module Chosen (point : Split.FirstPoint) (null : Split.LoopNull) where
  module C = Split.Chosen point null
  module R = Recognition.At Split.X (Connected.connected 3)
    (λ z → Integral.reduction 3 (fst z))
  G : Type
  G = typ Split.G
  multiply : G × G → G
  multiply = R.R.opposite

  module Calculation = Coproduct.At Split.X (Connected.connected 3)
    (λ z → Integral.reduction 3 (fst z)) C.equivalence
  private
    opaque
      input-coordinate : Calculation.T.x ≡ C.x
      input-coordinate = refl
      middle-coordinate : Calculation.T.a ≡ C.a
      middle-coordinate = C.middle-class
      loop-coordinate : C.x ≡ Calculation.R.x
      loop-coordinate = C.bottom-coordinate
    opaque
      identifies : Calculation.T.x ≡ Calculation.R.x
      identifies = input-coordinate ∙ loop-coordinate
  module Identified = Calculation.Identify identifies

  private
    Middle : H 2 G → H 4 G → Type
    Middle x a = pullH 4 multiply a ≡ plusH 4 (pullH 4 fst a)
      (plusH 4 (pullH 4 snd a) (cupH 2 2 (pullH 2 fst x) (pullH 2 snd x)))

  private
    opaque
      bottom-top : square 3 3 R.u ≡ cupH 3 3 R.u R.u
      bottom-top = SquareClass.top-three {W = typ Split.X} R.u
    opaque
      bottom-killed : square 3 3 R.u ≡ zeroH 6
      bottom-killed = SquareClass.null-class {W = typ Split.X} 3 3
        (λ (z : typ Split.X) → Integral.reduction 3 (fst z))
        (λ (z : typ Split.X) → fst (snd z))

  opaque
    bottom-square-zero : cupH 3 3 R.u R.u ≡ zeroH 6
    bottom-square-zero = sym bottom-top ∙ bottom-killed

  opaque
    bottom-primitive : pullH 2 multiply C.x ≡ plusH 2 (pullH 2 fst C.x) (pullH 2 snd C.x)
    bottom-primitive = R.opposite-primitive 2 C.x C.bottom-primitive

    middle-coproduct : pullH 4 multiply C.a ≡ plusH 4 (pullH 4 fst C.a)
      (plusH 4 (pullH 4 snd C.a) (cupH 2 2 (pullH 2 fst C.x) (pullH 2 snd C.x)))
    middle-coproduct = subst (Middle C.x) middle-coordinate
      (subst (λ x → Middle x Calculation.T.a) input-coordinate
        (Identified.middle-coproduct bottom-square-zero))

    last-primitive : pullH 5 multiply C.b ≡ plusH 5 (pullH 5 fst C.b) (pullH 5 snd C.b)
    last-primitive = R.opposite-primitive 5 C.b C.last-primitive
