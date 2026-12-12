{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveNormal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open Cubical.Data.Nat.PlusBis using (+'≡+; +'-comm)
open import Cubical.Data.Bool using (Bool; false; true)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH; cupH)
open import LW.AdemAlgebra using (degree-loop)
open import Hopf.ActionLaws using (zeroH; plusH)
open import Hopf.GeometricAdemExpansion using (square; square-zero)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveLowAlgebra as Low
open import Hopf.CriticalPrimitiveCoordinates using (G; p; a; b; scale; normal)

x : H 2 G
x = pullH 2 p Core.y
u : H 4 G
u = pullH 4 a (Core.ι 4)
w : H 5 G
w = pullH 5 b (Core.ι 5)

section : Core.P → G
section z = z , 0ₖ 4 , 0ₖ 5

cube : ∀ {W : Type} → H 2 W → H 6 W
cube {W} = Low.At.cube W

polynomial : ∀ {W : Type} → Bool → Bool → H 2 W → H 4 W → H 5 W → H 6 W
polynomial λ₃ η z v t = plusH 6 (scale 6 λ₃ (cube z))
  (plusH 6 (scale 6 η (cupH 2 4 z v)) (plusH 6 (square 4 2 v) (square 5 1 t)))

opaque
  power-one : Core.yPow 1 ≡ Core.y
  power-one = cong (subst (λ d → H d Core.P) (+'≡+ 2 0))
      (Cup.⌣-1ₕ {G'' = ℤ/2Ring} 2 Core.y)
    ∙ degree-loop (λ d → H d Core.P) 2 (+'≡+ 2 0) _
    ∙ degree-loop (λ d → H d Core.P) 2 (+'-comm 0 2) Core.y

  power-two : Core.yPow 2 ≡ cupH 2 2 Core.y Core.y
  power-two = degree-loop (λ d → H d Core.P) 4 (+'≡+ 2 2) _
    ∙ cong (cupH 2 2 Core.y) power-one

  power-three : Core.yPow 3 ≡ cube Core.y
  power-three = degree-loop (λ d → H d Core.P) 6 (+'≡+ 2 4) _
    ∙ cong (cupH 2 4 Core.y) power-two

  pull-scale : ∀ {V W : Type} n (f : V → W) (bit : Bool) (z : H n W)
    → pullH n f (scale n bit z) ≡ scale n bit (pullH n f z)
  pull-scale n f false z = refl
  pull-scale n f true z = refl

  scale-zero : ∀ {W : Type} n (bit : Bool) → scale {W} n bit (zeroH n) ≡ zeroH n
  scale-zero n false = refl
  scale-zero n true = refl

  pull-cube : ∀ {V W : Type} (f : V → W) (z : H 2 W)
    → pullH 6 f (cube z) ≡ cube (pullH 2 f z)
  pull-cube f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  pull-square : ∀ {V W : Type} m i (f : V → W) (z : H m W)
    → pullH _ f (square m i z) ≡ square m i (pullH m f z)
  pull-square m i f = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  pull-polynomial : ∀ {V W : Type} (f : V → W) (λ₃ η : Bool)
    (z : H 2 W) (v : H 4 W) (t : H 5 W)
    → pullH 6 f (polynomial λ₃ η z v t)
    ≡ polynomial λ₃ η (pullH 2 f z) (pullH 4 f v) (pullH 5 f t)
  pull-polynomial f false false = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ _ _ _ → refl
  pull-polynomial f false true = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ _ _ _ → refl
  pull-polynomial f true false = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ _ _ _ → refl
  pull-polynomial f true true = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) λ _ _ _ → refl

private
  scaled-cross : (η : Bool)
    → cupH 2 4 (pullH 2 p (scale 2 η Core.y)) u ≡ scale 6 η (cupH 2 4 x u)
  scaled-cross false = Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 u
  scaled-cross true = refl

opaque
  normal-polynomial : (λ₃ η : Bool) → normal λ₃ η true true ≡ polynomial λ₃ η x u w
  normal-polynomial λ₃ η = cong₂ (plusH 6)
    (pull-scale 6 p λ₃ (Core.yPow 3)
      ∙ cong (scale 6 λ₃) (cong (pullH 6 p) power-three ∙ pull-cube p Core.y))
    (cong (λ z → plusH 6 z (plusH 6 (square 4 2 u) (square 5 1 w))) (scaled-cross η))

  pull-normal : ∀ {W : Type} (f : W → G) (λ₃ η : Bool)
    → pullH 6 f (normal λ₃ η true true)
    ≡ polynomial λ₃ η (pullH 2 f x) (pullH 4 f u) (pullH 5 f w)
  pull-normal f λ₃ η = cong (pullH 6 f) (normal-polynomial λ₃ η)
    ∙ pull-polynomial f λ₃ η x u w

  zero-axes : ∀ {W : Type} (λ₃ η : Bool) (z : H 2 W)
    → polynomial λ₃ η z (zeroH 4) (zeroH 5) ≡ scale 6 λ₃ (cube z)
  zero-axes λ₃ η z = cong (plusH 6 (scale 6 λ₃ (cube z)))
      (cong₂ (plusH 6)
        (cong (scale 6 η) (Cup.⌣-0ₕ {G'' = ℤ/2Ring} 2 4 z) ∙ scale-zero 6 η)
        (cong₂ (plusH 6) (square-zero 4 2) (square-zero 5 1)
          ∙ E.lUnitₕ 6 (zeroH 6))
        ∙ E.lUnitₕ 6 (zeroH 6))
    ∙ E.rUnitₕ 6 (scale 6 λ₃ (cube z))

  zero-bottom : ∀ {W : Type} (λ₃ η : Bool) (v : H 4 W)
    → polynomial λ₃ η (zeroH 2) v (zeroH 5) ≡ square 4 2 v
  zero-bottom λ₃ η v = cong₂ (plusH 6)
      (cong (scale 6 λ₃) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 (cupH 2 2 (zeroH 2) (zeroH 2)))
        ∙ scale-zero 6 λ₃)
      (cong₂ (plusH 6)
        (cong (scale 6 η) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 v) ∙ scale-zero 6 η)
        (cong (plusH 6 (square 4 2 v)) (square-zero 5 1) ∙ E.rUnitₕ 6 (square 4 2 v))
        ∙ E.lUnitₕ 6 (square 4 2 v))
    ∙ E.lUnitₕ 6 (square 4 2 v)

  constant-coefficients : ∀ {W : Type} (z : H 2 W) (v : H 4 W) (t : H 5 W)
    → polynomial false false z v t ≡ plusH 6 (square 4 2 v) (square 5 1 t)
  constant-coefficients z v t = E.lUnitₕ 6 _ ∙ E.lUnitₕ 6 _
