{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesEndpointMaps where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Foundations.Pointed using (Pointed₀; _→∙_)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.SmashProduct.Base using (_⋀→_; ⋀→Smash; comm)
import Cubical.HITs.SetTruncation as ST
open import LW.CohBase using (cupH)
open import Hopf.BoundedKunnethEvaluation using (fund)
open import Hopf.DetectorProduct using (product-degree)
open import Hopf.GradedFamily using (map-path)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.LowValuesProductExpansion using (pull-cross; swap)
open import Hopf.SmashCohomology using (restriction-injective)
import Hopf.LowValuesProductLift as Lift
import Hopf.LowValuesEndpointSource as Source
import Hopf.SphereFiberLift as Sphere
import Hopf.CriticalEvaluationCore as S

module At (j : ℕ) where
  module L = Lift.At j
  module C = Source.At j
  module I = Sphere.At j L.a C.positive
  open L using (a; b; h; X; X∙; w)
  P∙ : Pointed₀
  P∙ = S.P , S.baseP 0
  Z = S.P × S₊ a
  Coh : ℕ → Type
  Coh n = S.H n Z

  module Pair (T : L.UniversalLift) (f : L.Lower)
    (point : f .fst (S.baseP 0) ≡ S.f₀ j a) (g : I.Lift) where
    f∙ : P∙ →∙ X∙
    f∙ = f .fst , point

    left right : C.Domain → S.F j b
    left z = T .fst .fst (⋀→Smash ((f∙ ⋀→ g .fst) z))
    right z = T .fst .fst (comm (⋀→Smash ((f∙ ⋀→ g .fst) z)))

    fp sp : Z → X
    fp z = f .fst (z .fst)
    sp z = g .fst .fst (z .snd)
    left-product right-product : Z → X × X
    left-product z = fp z , sp z
    right-product z = sp z , fp z

    opaque
      left-restriction : ∀ n (η : S.H n (S.F j b))
        → S.pull n C.quotient (S.pull n left η)
        ≡ S.pull n left-product (S.pull n (L.on-product T) η)
      left-restriction n η = pull-comp n C.quotient left η
        ∙ sym (pull-comp n left-product (L.on-product T) η)

      right-restriction : ∀ n (η : S.H n (S.F j b))
        → S.pull n C.quotient (S.pull n right η)
        ≡ S.pull n right-product (S.pull n (L.on-product T) η)
      right-restriction n η = pull-comp n C.quotient right η
        ∙ sym (pull-comp n right-product (L.on-product T) η)

    private
      f-bottom : S.pull a fp (S.u j a) ≡ S.pull a fst w
      f-bottom = sym (pull-comp a fst (f .fst) (S.u j a))
        ∙ map-path (S.pull a fst) (f .snd)
      sphere-bottom : S.pull a sp (S.u j a) ≡ S.pull a snd ST.∣ fund a .fst ∣₂
      sphere-bottom = sym (pull-comp a snd (g .fst .fst) (S.u j a))
        ∙ map-path (S.pull a snd) (g .snd)

      left-bottom : S.pull b left-product L.Cup.product-class ≡ C.Bottom.external-in-degree w
      left-bottom = pull-cross a a b (product-degree h h) fp sp (S.u j a) (S.u j a)
        ∙ map-path (subst Coh (product-degree h h)) (cong₂ (cupH a a) f-bottom sphere-bottom)
        ∙ swap a a b (product-degree h h) (product-degree h h)
          (S.pull a fst w) (S.pull a snd ST.∣ fund a .fst ∣₂)

      right-bottom : S.pull b right-product L.Cup.product-class ≡ C.Bottom.external-in-degree w
      right-bottom = pull-cross a a b (product-degree h h) sp fp (S.u j a) (S.u j a)
        ∙ map-path (subst Coh (product-degree h h)) (cong₂ (cupH a a) sphere-bottom f-bottom)

    opaque
      left-covers : S.pull b left (S.u j b) ≡ C.input
      left-covers = restriction-injective P∙ (S₊∙ a) b _ _
        (left-restriction b (S.u j b)
          ∙ map-path (S.pull b left-product) (L.covers-product T)
          ∙ left-bottom ∙ sym (C.Bottom.restriction-in-degree w))

      right-covers : S.pull b right (S.u j b) ≡ C.input
      right-covers = restriction-injective P∙ (S₊∙ a) b _ _
        (right-restriction b (S.u j b)
          ∙ map-path (S.pull b right-product) (L.covers-product T)
          ∙ right-bottom ∙ sym (C.Bottom.restriction-in-degree w))
