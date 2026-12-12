{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesProductLift where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat using (ℕ; suc; doubleℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import LW.CohBase using (cupH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.Dimensions using (pow2; pow2-positive)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.GradedFamily using (map-path)
import Hopf.CriticalEvaluationCore as S
import Hopf.LowValues as L
import Hopf.SmashCup as Smash
import Hopf.SuspendedDetectorLift as Lift
import Hopf.SuspendedDetectorPolynomial as Polynomial
open import Hopf.DetectorCartan using (even-row)
import Hopf.DetectorProduct as Powers

opaque
  pull-cast : {X Y : Type} (i k : ℕ) (p : i ≡ k) (f : X → Y) (x : S.H i Y)
    → S.pull k f (subst (λ n → S.H n Y) p x)
    ≡ subst (λ n → S.H n X) p (S.pull i f x)
  pull-cast {X} {Y} i k p f x = sym (substCommSlice
    (λ n → S.H n Y) (λ n → S.H n X) (λ n → S.pull n f) p x)

module At (j : ℕ) where
  h = pow2 j
  a = L.m j
  b = L.m (suc j)
  X = S.F j a
  X∙ : Pointed₀
  X∙ = X , S.f₀ j a
  w = S.yPow h
  x = S.yPow (pow2 (suc j))
  bottom∙ : X∙ →∙ EM∙ ℤ/2 a
  bottom∙ = S.p j a , refl
  module Cup = Smash.External X∙ X∙ a a b
    (Powers.product-degree h h) bottom∙ bottom∙

  private
    positive : 1 ≤ b
    positive = subst (1 ≤_) (sym (double-as-sum (pow2 (suc j))))
      (≤-trans (pow2-positive (suc j)) ≤SumLeft)
    module Build = Lift.At j b positive Cup.domain
    module PolynomialRow = Polynomial.FromRow even-row

  Lower : Type
  Lower = L.Lift j a w

  lower-lift : PT.∥ Lower ∥₁
  lower-lift = PT.map (λ { ((f , point) , covers) → f , covers })
    (PolynomialRow.Bottom.pointed j)

  -- This is the primary Cartan obligation on a fixed external cup
  -- cocycle. Solving it produces the actual smash-product lift.
  Vanishing : Type
  Vanishing = Build.Vanishing Cup.class

  UniversalLift : Type
  UniversalLift = Build.PointedLift Cup.class

  universal-lift : Vanishing → PT.∥ UniversalLift ∥₁
  universal-lift = Build.pointed-lift Cup.class

  on-product : UniversalLift → X × X → S.F j b
  on-product T xy = T .fst .fst (Cup.quotient xy)

  diagonal : Lower → S.P → X × X
  diagonal f z = f .fst z , f .fst z

  opaque
    covers-product : (T : UniversalLift) →
      S.pull b (on-product T) (S.u j b) ≡ Cup.product-class
    covers-product T = sym (pull-comp b Cup.quotient (T .fst .fst) (S.u j b))
      ∙ map-path (S.pull b Cup.quotient) (T .snd) ∙ Cup.restriction

    covers-diagonal : (f : Lower) →
      S.pull b (diagonal f) Cup.product-class ≡ x
    covers-diagonal f = pull-cast _ b (Powers.product-degree h h) (diagonal f)
        (cupH a a (S.pull a fst (S.u j a)) (S.pull a snd (S.u j a)))
      ∙ map-path (subst (λ n → S.H n S.P) (Powers.product-degree h h))
        (pull-cup a a (diagonal f) (S.pull a fst (S.u j a)) (S.pull a snd (S.u j a))
         ∙ cong₂ (cupH a a)
           (pull-comp a (diagonal f) fst (S.u j a) ∙ f .snd)
           (pull-comp a (diagonal f) snd (S.u j a) ∙ f .snd))
      ∙ Powers.cup-powers h h

  product : UniversalLift → Lower → L.Lift j b x
  product T f .fst z = on-product T (diagonal f z)
  product T f .snd = sym (pull-comp b (diagonal f) (on-product T) (S.u j b))
    ∙ map-path (S.pull b (diagonal f)) (covers-product T) ∙ covers-diagonal f
