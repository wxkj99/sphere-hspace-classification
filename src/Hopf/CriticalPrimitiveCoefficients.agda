{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH; cupH)
open import Hopf.ActionLaws using (zeroH; plusH)
open import Hopf.GeometricAdemExpansion using (square; square-zero)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveCross as Cross
import Hopf.CriticalPrimitiveRanks as Ranks
import Hopf.CriticalPrimitiveLowAlgebra as Low
import Hopf.CriticalPrimitiveNormal as N
import Hopf.CriticalPrimitiveSamples as Samples
import Hopf.DetectorSpace as Detector
import Hopf.DetectorCartan as Cartan
open import Hopf.CriticalPrimitiveCoordinates using (G; scale; normal)
open import Hopf.CriticalPrimitiveRestriction

opaque
  square-on-P : (z : H 4 Core.P) → square 4 2 z ≡ zeroH 6
  square-on-P z = choose (Ranks.rank-P4 z)
    where
    choose : (z ≡ zeroH 4) ⊎ (z ≡ Core.yPow 2) → square 4 2 z ≡ zeroH 6
    choose (inl p) = cong (square 4 2) p ∙ square-zero 4 2
    choose (inr p) = cong (square 4 2) p
      ∙ sym (substRefl {B = λ n → H n Core.P} (square 4 2 (Core.yPow 2)))
      ∙ Cartan.even-row 2 1 (1 , refl) refl

  normal-on-cover : (f : Core.P → G) → pullH 2 f N.x ≡ Core.y
    → pullH 6 f (normal true false true true) ≡ Core.yPow 3
  normal-on-cover f covers = N.pull-normal f true false
    ∙ cong (λ z → N.polynomial true false z (pullH 4 f N.u) (pullH 5 f N.w)) covers
    ∙ cong (plusH 6 (N.cube Core.y))
      (E.lUnitₕ 6 _
        ∙ cong₂ (plusH 6) (square-on-P (pullH 4 f N.u))
          (cong (square 5 1) (Detector.odd-zero 2 (pullH 5 f N.w)) ∙ square-zero 5 1)
        ∙ E.lUnitₕ 6 (zeroH 6))
    ∙ E.rUnitₕ 6 (N.cube Core.y) ∙ sym N.power-three

module At (μ : G × G → G)
  (multiply-x : pullH 2 μ N.x ≡ plusH 2 (pullH 2 fst N.x) (pullH 2 snd N.x))
  (multiply-a : pullH 4 μ N.u ≡ plusH 4 (pullH 4 fst N.u)
    (plusH 4 (pullH 4 snd N.u) (cupH 2 2 (pullH 2 fst N.x) (pullH 2 snd N.x))))
  (multiply-b : pullH 5 μ N.w ≡ plusH 5 (pullH 5 fst N.w) (pullH 5 snd N.w)) where

  private
    module S = Samples.At μ multiply-x multiply-a multiply-b

  opaque
    cross-coefficient : (λ₃ η : Bool) → Samples.Primitive μ (normal λ₃ η true true) → η ≡ false
    cross-coefficient λ₃ false prim = refl
    cross-coefficient λ₃ true prim = Empty.rec (Cross.first-nonzero
      (Low.At.cancel-summand Samples.First (scale 6 λ₃ (N.cube Samples.first-x))
        (square 4 2 Samples.first-a) Cross.first-detector equation))
      where
      equation : plusH 6 (scale 6 λ₃ (N.cube Samples.first-x))
          (plusH 6 Cross.first-detector (square 4 2 Samples.first-a))
        ≡ plusH 6 (scale 6 λ₃ (N.cube Samples.first-x)) (square 4 2 Samples.first-a)
      equation = sym (S.first-value λ₃)
        ∙ S.primitive-along (normal λ₃ true true true) prim Samples.first-left Samples.first-right
        ∙ cong₂ (plusH 6) (Samples.first-left-value λ₃ true) (Samples.first-right-value λ₃ true)

    cube-coefficient : (λ₃ : Bool) → Samples.Primitive μ (normal λ₃ false true true) → λ₃ ≡ true
    cube-coefficient false prim = Empty.rec (Cross.second-nonzero
      (sym S.second-value
        ∙ S.primitive-along (normal false false true true) prim Samples.second-left Samples.second-right
        ∙ cong₂ (plusH 6) Samples.second-left-value Samples.second-right-value
        ∙ E.lUnitₕ 6 (zeroH 6)))
    cube-coefficient true prim = refl

  opaque
    normal-from-coordinates : (v : H 6 G) → Samples.Primitive μ v
      → PT.∥ FiberCoordinates v ∥₁
      → v ≡ normal true false true true
    normal-from-coordinates v prim = PT.rec (ST.squash₂ _ _) build
      where
      build : FiberCoordinates v → v ≡ normal true false true true
      build d = FiberCoordinates.formula d
        ∙ cong₂ (λ λ₃ η → normal λ₃ η true true) cube-one cross-zero
        where
        λ₃ : Bool
        λ₃ = FiberCoordinates.λ₃ d
        η : Bool
        η = FiberCoordinates.η d
        prim-normal : Samples.Primitive μ (normal λ₃ η true true)
        prim-normal = subst (Samples.Primitive μ) (FiberCoordinates.formula d) prim
        cross-zero : η ≡ false
        cross-zero = cross-coefficient λ₃ η prim-normal
        cube-one : λ₃ ≡ true
        cube-one = cube-coefficient λ₃
          (subst (λ t → Samples.Primitive μ (normal λ₃ t true true)) cross-zero prim-normal)

    normal-form : (v : H 6 G) → Samples.Primitive μ v
      → pullH 6 inc-a v ≡ Ranks.sq2-ι4 → pullH 6 inc-b v ≡ Ranks.sq1-ι5
      → v ≡ normal true false true true
    normal-form v prim at-a at-b = normal-from-coordinates v prim (fiber-coordinates v at-a at-b)

    value : (v : H 6 G) → Samples.Primitive μ v
      → pullH 6 inc-a v ≡ Ranks.sq2-ι4 → pullH 6 inc-b v ≡ Ranks.sq1-ι5
      → (f : Core.P → G) → pullH 2 f N.x ≡ Core.y → pullH 6 f v ≡ Core.yPow 3
    value v prim at-a at-b f covers = cong (pullH 6 f) (normal-form v prim at-a at-b)
      ∙ normal-on-cover f covers

    section-value : (v : H 6 G) → Samples.Primitive μ v
      → pullH 6 inc-a v ≡ Ranks.sq2-ι4 → pullH 6 inc-b v ≡ Ranks.sq1-ι5
      → pullH 6 N.section v ≡ Core.yPow 3
    section-value v prim at-a at-b = value v prim at-a at-b N.section refl
