{-# OPTIONS --lossy-unification #-}
module Hopf.LowValuesEndpointExtraction where

open import Cubical.Foundations.Prelude hiding (Lift)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Sn using (S₊)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import LW.CohBase using (cupH)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus; zero-cast; zero-plus)
open import Hopf.LiftIndependence using (pull-comp)
open import Hopf.GradedFamily using (map-path)
open import Hopf.Dimensions using (pow2)
open import Hopf.BoundedKunnethEvaluation using (fund)
open import Hopf.LowValuesProductExpansion using (pull-cross; swap)
import Hopf.LowValuesProductExpansion as Expansion
import Hopf.LowValuesProduct as Product
import Hopf.LowValuesProductLift as Lift
import Hopf.LowValuesEndpointSource as Source
import Hopf.SphereFiberLift as Sphere
import Hopf.CriticalEvaluationCore as S

module Row (j e : ℕ) (positive : 0 < e) (short : suc e < pow2 (suc j)) where
  module U = Expansion.Row j e positive short
  module R = Product.Row j e positive short
  module L = Lift.At j
  module C = Source.At j
  module H = C.Higher e
  module I = Sphere.At j L.a C.positive
  open L using (a; b; X)
  n = b + e
  Z = S.P × S₊ a
  Coh : ℕ → Type
  Coh d = S.H d Z

  module Evaluate (f : L.Lower) (g : I.Lift) where
    fp : Z → X
    fp z = f .fst (z .fst)
    sp : Z → X
    sp z = g .fst .fst (z .snd)

    left right : Z → X × X
    left z = fp z , sp z
    right z = sp z , fp z

    private
      f-pull : ∀ d (α : S.H d X) → S.pull d fp α ≡ S.pull d fst (S.pull d (f .fst) α)
      f-pull d α = sym (pull-comp d fst (f .fst) α)
      sphere-bottom : S.pull a sp (S.u j a) ≡ S.pull a snd (S.pull a (g .fst .fst) (S.u j a))
      sphere-bottom = sym (pull-comp a snd (g .fst .fst) (S.u j a))

      sphere-high : ∀ r → 0 < r → (α : S.H (a + r) X) → S.pull (a + r) sp α ≡ zeroH (a + r)
      sphere-high r rp α = sym (pull-comp (a + r) snd (g .fst .fst) α)
        ∙ map-path (S.pull (a + r) snd)
          (Sphere.above-sphere a r C.positive rp (S.pull (a + r) (g .fst .fst) α))

      opaque
        left-end : ∀ α → S.pull n left (U.left-term α)
          ≡ H.external-in-degree (S.pull (a + e) (f .fst) α)
        left-end α = pull-cross (a + e) a n U.grade fp sp α (S.u j a)
          ∙ map-path (subst Coh U.grade) (cong₂ (cupH (a + e) a)
            (f-pull (a + e) α) (sphere-bottom ∙ map-path (S.pull a snd) (g .snd)))
          ∙ swap (a + e) a n U.grade (C.grade e)
            (S.pull (a + e) fst (S.pull (a + e) (f .fst) α))
            (S.pull a snd ST.∣ fund a .fst ∣₂)

        left-other : ∀ β → S.pull n left (U.right-term β) ≡ zeroH n
        left-other β = pull-cross a (a + e) n U.reverse-grade fp sp (S.u j a) β
          ∙ map-path (subst Coh U.reverse-grade)
            (map-path (cupH a (a + e) (S.pull a fp (S.u j a))) (sphere-high e positive β)
              ∙ Cup.⌣-0ₕ {G'' = ℤ/2Ring} a (a + e) (S.pull a fp (S.u j a)))
          ∙ zero-cast U.reverse-grade

        right-other : ∀ α → S.pull n right (U.left-term α) ≡ zeroH n
        right-other α = pull-cross (a + e) a n U.grade sp fp α (S.u j a)
          ∙ map-path (subst Coh U.grade)
            (map-path (λ x → cupH (a + e) a x (S.pull a fp (S.u j a))) (sphere-high e positive α)
              ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} (a + e) a (S.pull a fp (S.u j a)))
          ∙ zero-cast U.grade

        right-end : ∀ β → S.pull n right (U.right-term β)
          ≡ H.external-in-degree (S.pull (a + e) (f .fst) β)
        right-end β = pull-cross a (a + e) n U.reverse-grade sp fp (S.u j a) β
          ∙ map-path (subst Coh U.reverse-grade) (cong₂ (cupH a (a + e))
            (sphere-bottom ∙ map-path (S.pull a snd) (g .snd)) (f-pull (a + e) β))
          ∙ map-path (λ p → subst Coh p
            (cupH a (a + e) (S.pull a snd ST.∣ fund a .fst ∣₂)
              (S.pull (a + e) fst (S.pull (a + e) (f .fst) β))))
            (isSetℕ _ _ U.reverse-grade (C.grade e))

        interior-left : ∀ r → S.pull n left (U.interior r) ≡ zeroH n
        interior-left R.nil = refl
        interior-left (R.term r s rp sp′ balance deg α β more) =
          sym (pull-plus n left
            (subst (λ k → S.H k (X × X)) deg
              (cupH (a + r) (a + s) (S.pull (a + r) fst α) (S.pull (a + s) snd β)))
            (U.interior more))
          ∙ cong₂ (plusH n)
            (pull-cross (a + r) (a + s) n deg fp sp α β
              ∙ map-path (subst Coh deg)
                (map-path (cupH (a + r) (a + s) (S.pull (a + r) fp α)) (sphere-high s sp′ β)
                  ∙ Cup.⌣-0ₕ {G'' = ℤ/2Ring} (a + r) (a + s) (S.pull (a + r) fp α))
              ∙ zero-cast deg) (interior-left more)
          ∙ zero-plus n

        interior-right : ∀ r → S.pull n right (U.interior r) ≡ zeroH n
        interior-right R.nil = refl
        interior-right (R.term r s rp sp′ balance deg α β more) =
          sym (pull-plus n right
            (subst (λ k → S.H k (X × X)) deg
              (cupH (a + r) (a + s) (S.pull (a + r) fst α) (S.pull (a + s) snd β)))
            (U.interior more))
          ∙ cong₂ (plusH n)
            (pull-cross (a + r) (a + s) n deg sp fp α β
              ∙ map-path (subst Coh deg)
                (map-path (λ x → cupH (a + r) (a + s) x (S.pull (a + s) fp β)) (sphere-high r rp α)
                  ∙ Cup.0ₕ-⌣ {G'' = ℤ/2Ring} (a + r) (a + s) (S.pull (a + s) fp β))
              ∙ zero-cast deg) (interior-right more)
          ∙ zero-plus n

    opaque
      extract-left : (r : U.Shape) → S.pull n left (U.Shape.sum r)
        ≡ H.external-in-degree (S.pull (a + e) (f .fst) (U.Shape.left r))
      extract-left r = sym (pull-plus n left
          (plusH n (U.left-term (U.Shape.left r)) (U.right-term (U.Shape.right r))) (U.interior (U.Shape.middle r)))
        ∙ cong₂ (plusH n)
          (sym (pull-plus n left (U.left-term (U.Shape.left r)) (U.right-term (U.Shape.right r)))
            ∙ cong₂ (plusH n) (left-end (U.Shape.left r)) (left-other (U.Shape.right r))
            ∙ E.rUnitₕ n _) (interior-left (U.Shape.middle r))
        ∙ E.rUnitₕ n _

      extract-right : (r : U.Shape) → S.pull n right (U.Shape.sum r)
        ≡ H.external-in-degree (S.pull (a + e) (f .fst) (U.Shape.right r))
      extract-right r = sym (pull-plus n right
          (plusH n (U.left-term (U.Shape.left r)) (U.right-term (U.Shape.right r))) (U.interior (U.Shape.middle r)))
        ∙ cong₂ (plusH n)
          (sym (pull-plus n right (U.left-term (U.Shape.left r)) (U.right-term (U.Shape.right r)))
            ∙ cong₂ (plusH n) (right-other (U.Shape.left r)) (right-end (U.Shape.right r))
            ∙ E.lUnitₕ n _) (interior-right (U.Shape.middle r))
        ∙ E.rUnitₕ n _
