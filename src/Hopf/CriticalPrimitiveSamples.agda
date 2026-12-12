{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveSamples where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH; cupH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp; const-zero)
open import Hopf.GeometricAdemExpansion using (square; square-zero)
open import Hopf.BoundedKunnethEvaluation using (fund)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveSphereInput as Sphere
import Hopf.CriticalPrimitiveCross as Cross
import Hopf.CriticalPrimitiveLowAlgebra as Low
import Hopf.CriticalPrimitiveNormal as N
open import Hopf.CriticalPrimitiveCoordinates using (G; scale; normal)
open import Hopf.CriticalPrimitiveRestriction using (inc-a)

First : Type
First = Core.P × Core.K 4
first-left first-right : First → G
first-left z = N.section (fst z)
first-right z = inc-a (snd z)
first-x : H 2 First
first-x = pullH 2 fst Core.y
first-a : H 4 First
first-a = pullH 4 snd (Core.ι 4)

Second : Type
Second = S₊ 2 × Core.P
second-left second-right : Second → G
second-left z = N.section (Sphere.sphere .fst (fst z))
second-right z = N.section (snd z)
s : H 2 Second
s = pullH 2 fst ST.∣ fund 2 .fst ∣₂
y : H 2 Second
y = pullH 2 snd Core.y

opaque
  first-right-x : pullH 2 first-right N.x ≡ zeroH 2
  first-right-x = pull-comp 2 first-right Hopf.CriticalPrimitiveCoordinates.p Core.y
    ∙ const-zero 2 (1 , refl) (Core.baseP 0) Core.y

  second-left-x : pullH 2 second-left N.x ≡ s
  second-left-x = cong (pullH 2 fst) Sphere.bottom

  first-left-value : ∀ λ₃ η → pullH 6 first-left (normal λ₃ η true true)
    ≡ scale 6 λ₃ (N.cube first-x)
  first-left-value λ₃ η = N.pull-normal first-left λ₃ η ∙ N.zero-axes λ₃ η first-x

  first-right-value : ∀ λ₃ η → pullH 6 first-right (normal λ₃ η true true)
    ≡ square 4 2 first-a
  first-right-value λ₃ η = N.pull-normal first-right λ₃ η
    ∙ cong (λ z → N.polynomial λ₃ η z first-a (zeroH 5)) first-right-x
    ∙ N.zero-bottom λ₃ η first-a

  second-left-value : pullH 6 second-left (normal false false true true) ≡ zeroH 6
  second-left-value = N.pull-normal second-left false false
    ∙ N.zero-axes false false (pullH 2 second-left N.x)

  second-right-value : pullH 6 second-right (normal false false true true) ≡ zeroH 6
  second-right-value = N.pull-normal second-right false false ∙ N.zero-axes false false y

private
  sphere-one : square 2 1 s ≡ zeroH 3
  sphere-one = sym (N.pull-square 2 1 fst ST.∣ fund 2 .fst ∣₂)
    ∙ cong (pullH 3 fst) (Sphere.degree-three-zero (square 2 1 ST.∣ fund 2 .fst ∣₂))
  sphere-two : square 2 2 s ≡ zeroH 4
  sphere-two = sym (N.pull-square 2 2 fst ST.∣ fund 2 .fst ∣₂)
    ∙ cong (pullH 4 fst) (Sphere.degree-four-zero (square 2 2 ST.∣ fund 2 .fst ∣₂))

opaque
  second-square : square 4 2 (cupH 2 2 s y) ≡ Cross.second-detector
  second-square = Low.At.SquareCup.formula Second s y sphere-one sphere-two
    ∙ cong (cupH 2 4 s)
      (sym (pull-cup 2 2 snd Core.y Core.y) ∙ cong (pullH 4 snd) (sym N.power-two))

Primitive : (G × G → G) → H 6 G → Type
Primitive μ v = pullH 6 μ v ≡ plusH 6 (pullH 6 fst v) (pullH 6 snd v)

module At (μ : G × G → G)
  (multiply-x : pullH 2 μ N.x ≡ plusH 2 (pullH 2 fst N.x) (pullH 2 snd N.x))
  (multiply-a : pullH 4 μ N.u ≡ plusH 4 (pullH 4 fst N.u)
    (plusH 4 (pullH 4 snd N.u) (cupH 2 2 (pullH 2 fst N.x) (pullH 2 snd N.x))))
  (multiply-b : pullH 5 μ N.w ≡ plusH 5 (pullH 5 fst N.w) (pullH 5 snd N.w)) where

  compose : ∀ {W : Type} → (W → G) → (W → G) → W → G
  compose f g z = μ (f z , g z)

  opaque
    x-law : ∀ {W : Type} (f g : W → G)
      → pullH 2 (compose f g) N.x ≡ plusH 2 (pullH 2 f N.x) (pullH 2 g N.x)
    x-law f g = sym (pull-comp 2 (λ z → f z , g z) μ N.x)
      ∙ cong (pullH 2 (λ z → f z , g z)) multiply-x

    a-law : ∀ {W : Type} (f g : W → G)
      → pullH 4 (compose f g) N.u ≡ plusH 4 (pullH 4 f N.u)
        (plusH 4 (pullH 4 g N.u) (cupH 2 2 (pullH 2 f N.x) (pullH 2 g N.x)))
    a-law f g = sym (pull-comp 4 (λ z → f z , g z) μ N.u)
      ∙ cong (pullH 4 (λ z → f z , g z)) multiply-a

    b-law : ∀ {W : Type} (f g : W → G)
      → pullH 5 (compose f g) N.w ≡ plusH 5 (pullH 5 f N.w) (pullH 5 g N.w)
    b-law f g = sym (pull-comp 5 (λ z → f z , g z) μ N.w)
      ∙ cong (pullH 5 (λ z → f z , g z)) multiply-b

    primitive-along : (v : H 6 G) → Primitive μ v → ∀ {W : Type} (f g : W → G)
      → pullH 6 (compose f g) v ≡ plusH 6 (pullH 6 f v) (pullH 6 g v)
    primitive-along v prim {W} f g = sym (pull-comp 6 pair μ v)
      ∙ cong (pullH 6 pair) prim
      ∙ sym (pull-plus 6 pair (pullH 6 fst v) (pullH 6 snd v))
      ∙ cong₂ (plusH 6) (pull-comp 6 pair fst v) (pull-comp 6 pair snd v)
      where
      pair : W → G × G
      pair = λ z → f z , g z

  first : First → G
  first = compose first-left first-right
  second : Second → G
  second = compose second-left second-right

  opaque
    first-bottom : pullH 2 first N.x ≡ first-x
    first-bottom = x-law first-left first-right
      ∙ cong (plusH 2 first-x) first-right-x ∙ E.rUnitₕ 2 first-x
    first-four : pullH 4 first N.u ≡ first-a
    first-four = a-law first-left first-right
      ∙ cong (λ z → plusH 4 (zeroH 4) (plusH 4 first-a (cupH 2 2 first-x z))) first-right-x
      ∙ E.lUnitₕ 4 _
      ∙ cong (plusH 4 first-a) (Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 2 first-x)
      ∙ E.rUnitₕ 4 first-a
    first-five : pullH 5 first N.w ≡ zeroH 5
    first-five = b-law first-left first-right ∙ E.lUnitₕ 5 (zeroH 5)
    second-four : pullH 4 second N.u ≡ cupH 2 2 s y
    second-four = a-law second-left second-right
      ∙ E.lUnitₕ 4 _ ∙ E.lUnitₕ 4 _ ∙ cong (λ z → cupH 2 2 z y) second-left-x
    second-five : pullH 5 second N.w ≡ zeroH 5
    second-five = b-law second-left second-right ∙ E.lUnitₕ 5 (zeroH 5)

  opaque
    first-value : (λ₃ : Bool) → pullH 6 first (normal λ₃ true true true)
      ≡ plusH 6 (scale 6 λ₃ (N.cube first-x))
        (plusH 6 Cross.first-detector (square 4 2 first-a))
    first-value λ₃ = N.pull-normal first λ₃ true
      ∙ (λ i → N.polynomial λ₃ true (first-bottom i) (first-four i) (first-five i))
      ∙ cong (λ z → plusH 6 (scale 6 λ₃ (N.cube first-x))
          (plusH 6 Cross.first-detector (plusH 6 (square 4 2 first-a) z))) (square-zero 5 1)
      ∙ cong (λ z → plusH 6 (scale 6 λ₃ (N.cube first-x)) (plusH 6 Cross.first-detector z))
        (E.rUnitₕ 6 (square 4 2 first-a))

    second-value : pullH 6 second (normal false false true true) ≡ Cross.second-detector
    second-value = N.pull-normal second false false
      ∙ N.constant-coefficients (pullH 2 second N.x) (pullH 4 second N.u) (pullH 5 second N.w)
      ∙ cong₂ (plusH 6) (cong (square 4 2) second-four)
        (cong (square 5 1) second-five ∙ square-zero 5 1)
      ∙ E.rUnitₕ 6 (square 4 2 (cupH 2 2 s y)) ∙ second-square
