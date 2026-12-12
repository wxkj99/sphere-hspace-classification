{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveFiberCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (H; pullH; cupH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp; const-zero)
open import Hopf.GeometricAdemExpansion using (square; square-zero)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveNormal as N
import Hopf.CriticalPrimitiveRanks as Ranks
open import Hopf.CriticalPrimitiveCoordinates
open import Hopf.CriticalPrimitiveRestriction using (FiberCoordinates)

polynomial : ∀ {W : Type} → Bool → Bool → Bool → Bool
  → H 2 W → H 4 W → H 5 W → H 6 W
polynomial λ₃ η ξ ζ x a b = plusH 6 (scale 6 λ₃ (N.cube x))
  (plusH 6 (scale 6 η (cupH 2 4 x a))
    (plusH 6 (scale 6 ξ (square 4 2 a)) (scale 6 ζ (square 5 1 b))))

opaque
  pull-polynomial : ∀ {V W : Type} (f : V → W) (λ₃ η ξ ζ : Bool)
    (x : H 2 W) (a : H 4 W) (b : H 5 W)
    → pullH 6 f (polynomial λ₃ η ξ ζ x a b)
    ≡ polynomial λ₃ η ξ ζ (pullH 2 f x) (pullH 4 f a) (pullH 5 f b)
  pull-polynomial {V} {W} f λ₃ η ξ ζ x a b = sym (pull-plus 6 f l (plusH 6 c (plusH 6 r t)))
    ∙ cong₂ (plusH 6) (N.pull-scale 6 f λ₃ (N.cube x) ∙ cong (scale 6 λ₃) (N.pull-cube f x))
      (sym (pull-plus 6 f c (plusH 6 r t))
        ∙ cong₂ (plusH 6)
          (N.pull-scale 6 f η (cupH 2 4 x a) ∙ cong (scale 6 η) (pull-cup 2 4 f x a))
          (sym (pull-plus 6 f r t)
            ∙ cong₂ (plusH 6)
              (N.pull-scale 6 f ξ (square 4 2 a) ∙ cong (scale 6 ξ) (N.pull-square 4 2 f a))
              (N.pull-scale 6 f ζ (square 5 1 b) ∙ cong (scale 6 ζ) (N.pull-square 5 1 f b))))
    where
    l c r t : H 6 W
    l = scale 6 λ₃ (N.cube x)
    c = scale 6 η (cupH 2 4 x a)
    r = scale 6 ξ (square 4 2 a)
    t = scale 6 ζ (square 5 1 b)

private
  scaled-cross : (η : Bool)
    → cupH 2 4 (pullH 2 p (scale 2 η Core.y)) N.u ≡ scale 6 η (cupH 2 4 N.x N.u)
  scaled-cross false = Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 N.u
  scaled-cross true = refl

opaque
  normal-polynomial : (λ₃ η ξ ζ : Bool)
    → normal λ₃ η ξ ζ ≡ polynomial λ₃ η ξ ζ N.x N.u N.w
  normal-polynomial λ₃ η ξ ζ = cong₂ (plusH 6)
    (N.pull-scale 6 p λ₃ (Core.yPow 3)
      ∙ cong (scale 6 λ₃) (cong (pullH 6 p) N.power-three ∙ N.pull-cube p Core.y))
    (cong₂ (plusH 6) (scaled-cross η)
      (cong₂ (plusH 6) (N.pull-scale 6 a ξ Ranks.sq2-ι4) (N.pull-scale 6 b ζ Ranks.sq1-ι5)))

  pull-normal : ∀ {W : Type} (f : W → G) (λ₃ η ξ ζ : Bool)
    → pullH 6 f (normal λ₃ η ξ ζ)
    ≡ polynomial λ₃ η ξ ζ (pullH 2 f N.x) (pullH 4 f N.u) (pullH 5 f N.w)
  pull-normal f λ₃ η ξ ζ = cong (pullH 6 f) (normal-polynomial λ₃ η ξ ζ)
    ∙ pull-polynomial f λ₃ η ξ ζ N.x N.u N.w

  axis-four : ∀ {W : Type} (λ₃ η ξ ζ : Bool) (a : H 4 W)
    → polynomial λ₃ η ξ ζ (zeroH 2) a (zeroH 5) ≡ scale 6 ξ (square 4 2 a)
  axis-four λ₃ η ξ ζ a = cong₂ (plusH 6)
      (cong (scale 6 λ₃) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 (cupH 2 2 (zeroH 2) (zeroH 2)))
        ∙ N.scale-zero 6 λ₃)
      (cong₂ (plusH 6)
        (cong (scale 6 η) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 a) ∙ N.scale-zero 6 η)
        (cong (plusH 6 (scale 6 ξ (square 4 2 a)))
          (cong (scale 6 ζ) (square-zero 5 1) ∙ N.scale-zero 6 ζ)
          ∙ E.rUnitₕ 6 (scale 6 ξ (square 4 2 a)))
        ∙ E.lUnitₕ 6 (scale 6 ξ (square 4 2 a)))
    ∙ E.lUnitₕ 6 (scale 6 ξ (square 4 2 a))

  axis-five : ∀ {W : Type} (λ₃ η ξ ζ : Bool) (b : H 5 W)
    → polynomial λ₃ η ξ ζ (zeroH 2) (zeroH 4) b ≡ scale 6 ζ (square 5 1 b)
  axis-five λ₃ η ξ ζ b = cong₂ (plusH 6)
      (cong (scale 6 λ₃) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 (cupH 2 2 (zeroH 2) (zeroH 2)))
        ∙ N.scale-zero 6 λ₃)
      (cong₂ (plusH 6)
        (cong (scale 6 η) (Cup.0ₕ-⌣ {G'' = ℤ/2Ring} 2 4 (zeroH 4)) ∙ N.scale-zero 6 η)
        (cong (λ t → plusH 6 t (scale 6 ζ (square 5 1 b)))
          (cong (scale 6 ξ) (square-zero 4 2) ∙ N.scale-zero 6 ξ)
          ∙ E.lUnitₕ 6 (scale 6 ζ (square 5 1 b)))
        ∙ E.lUnitₕ 6 (scale 6 ζ (square 5 1 b)))
    ∙ E.lUnitₕ 6 (scale 6 ζ (square 5 1 b))

Fiber : Type
Fiber = Core.K 4 × Core.K 5
fiber-value : H 6 Fiber
fiber-value = plusH 6 (pullH 6 fst Ranks.sq2-ι4) (pullH 6 snd Ranks.sq1-ι5)

private
  in-four : Core.K 4 → Fiber
  in-four z = z , 0ₖ 5
  in-five : Core.K 5 → Fiber
  in-five z = 0ₖ 4 , z
  id-pull : ∀ {W : Type} (z : H 6 W) → pullH 6 (λ z → z) z ≡ z
  id-pull = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  opaque
    value-four : pullH 6 in-four fiber-value ≡ Ranks.sq2-ι4
    value-four = sym (pull-plus 6 in-four (pullH 6 fst Ranks.sq2-ι4) (pullH 6 snd Ranks.sq1-ι5))
      ∙ cong₂ (plusH 6) (pull-comp 6 in-four fst Ranks.sq2-ι4 ∙ id-pull Ranks.sq2-ι4)
        (pull-comp 6 in-four snd Ranks.sq1-ι5 ∙ const-zero 6 (5 , refl) (0ₖ 5) Ranks.sq1-ι5)
      ∙ E.rUnitₕ 6 Ranks.sq2-ι4
    value-five : pullH 6 in-five fiber-value ≡ Ranks.sq1-ι5
    value-five = sym (pull-plus 6 in-five (pullH 6 fst Ranks.sq2-ι4) (pullH 6 snd Ranks.sq1-ι5))
      ∙ cong₂ (plusH 6)
        (pull-comp 6 in-five fst Ranks.sq2-ι4 ∙ const-zero 6 (5 , refl) (0ₖ 4) Ranks.sq2-ι4)
        (pull-comp 6 in-five snd Ranks.sq1-ι5 ∙ id-pull Ranks.sq1-ι5)
      ∙ E.lUnitₕ 6 Ranks.sq1-ι5

  detect-four : (ξ : Bool) → scale 6 ξ Ranks.sq2-ι4 ≡ Ranks.sq2-ι4 → ξ ≡ true
  detect-four false h = Empty.rec (Ranks.sq2-ι4-nonzero (sym h))
  detect-four true h = refl
  detect-five : (ζ : Bool) → scale 6 ζ Ranks.sq1-ι5 ≡ Ranks.sq1-ι5 → ζ ≡ true
  detect-five false h = Empty.rec (Ranks.sq1-ι5-nonzero (sym h))
  detect-five true h = refl

module At (r : Fiber → G)
  (bottom : pullH 2 r N.x ≡ zeroH 2)
  (middle : pullH 4 r N.u ≡ pullH 4 fst (Core.ι 4))
  (last : pullH 5 r N.w ≡ pullH 5 snd (Core.ι 5)) where
  private
    r₄ : Core.K 4 → G
    r₄ z = r (in-four z)
    r₅ : Core.K 5 → G
    r₅ z = r (in-five z)
    opaque
      at-four : ∀ λ₃ η ξ ζ → pullH 6 r₄ (normal λ₃ η ξ ζ) ≡ scale 6 ξ Ranks.sq2-ι4
      at-four λ₃ η ξ ζ = pull-normal r₄ λ₃ η ξ ζ
        ∙ (λ i → polynomial λ₃ η ξ ζ
            ((sym (pull-comp 2 in-four r N.x) ∙ cong (pullH 2 in-four) bottom) i)
            ((sym (pull-comp 4 in-four r N.u) ∙ cong (pullH 4 in-four) middle) i)
            ((sym (pull-comp 5 in-four r N.w) ∙ cong (pullH 5 in-four) last) i))
        ∙ axis-four λ₃ η ξ ζ (Core.ι 4)
      at-five : ∀ λ₃ η ξ ζ → pullH 6 r₅ (normal λ₃ η ξ ζ) ≡ scale 6 ζ Ranks.sq1-ι5
      at-five λ₃ η ξ ζ = pull-normal r₅ λ₃ η ξ ζ
        ∙ (λ i → polynomial λ₃ η ξ ζ
            ((sym (pull-comp 2 in-five r N.x) ∙ cong (pullH 2 in-five) bottom) i)
            ((sym (pull-comp 4 in-five r N.u) ∙ cong (pullH 4 in-five) middle) i)
            ((sym (pull-comp 5 in-five r N.w) ∙ cong (pullH 5 in-five) last) i))
        ∙ axis-five λ₃ η ξ ζ (Core.ι 5)

  opaque
    fiber-coordinates : (v : H 6 G) → pullH 6 r v ≡ fiber-value → PT.∥ FiberCoordinates v ∥₁
    fiber-coordinates v restriction = PT.map build (coordinates v)
      where
      at-r₄ : pullH 6 r₄ v ≡ Ranks.sq2-ι4
      at-r₄ = sym (pull-comp 6 in-four r v) ∙ cong (pullH 6 in-four) restriction ∙ value-four
      at-r₅ : pullH 6 r₅ v ≡ Ranks.sq1-ι5
      at-r₅ = sym (pull-comp 6 in-five r v) ∙ cong (pullH 6 in-five) restriction ∙ value-five
      build : Coordinates v → FiberCoordinates v
      build d = Coordinates.λ₃ d , Coordinates.η d , Coordinates.formula d
        ∙ cong₂ (normal (Coordinates.λ₃ d) (Coordinates.η d)) fix-four fix-five
        where
        fix-four : Coordinates.ξ d ≡ true
        fix-four = detect-four (Coordinates.ξ d)
          (sym (at-four _ _ _ _) ∙ cong (pullH 6 r₄) (sym (Coordinates.formula d)) ∙ at-r₄)
        fix-five : Coordinates.ζ d ≡ true
        fix-five = detect-five (Coordinates.ζ d)
          (sym (at-five _ _ _ _) ∙ cong (pullH 6 r₅) (sym (Coordinates.formula d)) ∙ at-r₅)
