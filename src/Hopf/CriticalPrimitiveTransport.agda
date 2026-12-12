{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; secEq; retEq)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import LW.CohBase using (H; pullH; cupH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveNormal as N
import Hopf.CriticalPrimitiveRanks as Ranks
import Hopf.CriticalPrimitiveSamples as Samples
import Hopf.CriticalPrimitiveRestriction as Restriction
import Hopf.CriticalPrimitiveCoefficients as Coefficients
import Hopf.CriticalPrimitiveFiberCoordinates as FiberCoordinates
open import Hopf.CriticalPrimitiveCoordinates using (G)

-- All multiplication is kept on Z. The equivalence only supplies the
-- three cohomology coordinates and the finite-product classification.
module At (Z : Type) (equivalence : Z ≃ G) (multiply : Z × Z → Z) where
  forward : Z → G
  forward = fst equivalence
  backward : G → Z
  backward = invEq equivalence
  x : H 2 Z
  x = pullH 2 forward N.x
  a : H 4 Z
  a = pullH 4 forward N.u
  b : H 5 Z
  b = pullH 5 forward N.w
  Primitive : H 6 Z → Type
  Primitive v = pullH 6 multiply v ≡ plusH 6 (pullH 6 fst v) (pullH 6 snd v)
  product-class : H 6 Z → H 6 G
  product-class v = pullH 6 backward v
  axis-a : Core.K 4 → Z
  axis-a z = backward (Restriction.inc-a z)
  axis-b : Core.K 5 → Z
  axis-b z = backward (Restriction.inc-b z)
  section : Core.P → Z
  section z = backward (N.section z)

  private
    pair-backward : G × G → Z × Z
    pair-backward z = backward (fst z) , backward (snd z)
    product-multiply : G × G → G
    product-multiply z = forward (multiply (pair-backward z))

  opaque
    inverse-pull : ∀ n (c : H n G) → pullH n backward (pullH n forward c) ≡ c
    inverse-pull n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ z → cong f (secEq equivalence z))

    forward-pull : ∀ n (c : H n Z) → pullH n forward (pullH n backward c) ≡ c
    forward-pull n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
      cong ST.∣_∣₂ (funExt λ z → cong f (retEq equivalence z))

  private
    opaque
      multiply-pull : ∀ n (c : H n G)
        → pullH n product-multiply c ≡ pullH n pair-backward (pullH n multiply (pullH n forward c))
      multiply-pull n = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
      pair-first : ∀ n (c : H n G)
        → pullH n pair-backward (pullH n fst (pullH n forward c)) ≡ pullH n fst c
      pair-first n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (funExt λ z → cong f (secEq equivalence (fst z)))
      pair-second : ∀ n (c : H n G)
        → pullH n pair-backward (pullH n snd (pullH n forward c)) ≡ pullH n snd c
      pair-second n = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (funExt λ z → cong f (secEq equivalence (snd z)))
      value-multiply : (v : H 6 Z)
        → pullH 6 product-multiply (product-class v) ≡ pullH 6 pair-backward (pullH 6 multiply v)
      value-multiply = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (funExt λ z → cong f (retEq equivalence (multiply (pair-backward z))))
      value-first : (v : H 6 Z)
        → pullH 6 pair-backward (pullH 6 fst v) ≡ pullH 6 fst (product-class v)
      value-first = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl
      value-second : (v : H 6 Z)
        → pullH 6 pair-backward (pullH 6 snd v) ≡ pullH 6 snd (product-class v)
      value-second = ST.elim (λ _ → ST.isSetPathImplicit) λ _ → refl

  opaque
    section-bottom : pullH 2 section x ≡ Core.y
    section-bottom = sym (pull-comp 2 N.section backward x)
      ∙ cong (pullH 2 N.section) (inverse-pull 2 N.x)

    product-primitive : (v : H 6 Z) → Primitive v → Samples.Primitive product-multiply (product-class v)
    product-primitive v prim = value-multiply v ∙ cong (pullH 6 pair-backward) prim
      ∙ sym (pull-plus 6 pair-backward (pullH 6 fst v) (pullH 6 snd v))
      ∙ cong₂ (plusH 6) (value-first v) (value-second v)

    value-pull : ∀ {W : Type} (f : W → Z) (v : H 6 Z)
      → pullH 6 (λ z → forward (f z)) (product-class v) ≡ pullH 6 f v
    value-pull f = ST.elim (λ _ → ST.isSetPathImplicit) λ c →
      cong ST.∣_∣₂ (funExt λ z → cong c (retEq equivalence (f z)))

  module Apply
    (multiply-x : pullH 2 multiply x ≡ plusH 2 (pullH 2 fst x) (pullH 2 snd x))
    (multiply-a : pullH 4 multiply a ≡ plusH 4 (pullH 4 fst a)
      (plusH 4 (pullH 4 snd a) (cupH 2 2 (pullH 2 fst x) (pullH 2 snd x))))
    (multiply-b : pullH 5 multiply b ≡ plusH 5 (pullH 5 fst b) (pullH 5 snd b)) where

    private
      opaque
        product-x : pullH 2 product-multiply N.x ≡ plusH 2 (pullH 2 fst N.x) (pullH 2 snd N.x)
        product-x = multiply-pull 2 N.x ∙ cong (pullH 2 pair-backward) multiply-x
          ∙ sym (pull-plus 2 pair-backward (pullH 2 fst x) (pullH 2 snd x))
          ∙ cong₂ (plusH 2) (pair-first 2 N.x) (pair-second 2 N.x)
        product-a : pullH 4 product-multiply N.u ≡ plusH 4 (pullH 4 fst N.u)
          (plusH 4 (pullH 4 snd N.u) (cupH 2 2 (pullH 2 fst N.x) (pullH 2 snd N.x)))
        product-a = multiply-pull 4 N.u ∙ cong (pullH 4 pair-backward) multiply-a
          ∙ sym (pull-plus 4 pair-backward (pullH 4 fst a)
            (plusH 4 (pullH 4 snd a) (cupH 2 2 (pullH 2 fst x) (pullH 2 snd x))))
          ∙ cong₂ (plusH 4) (pair-first 4 N.u)
            (sym (pull-plus 4 pair-backward (pullH 4 snd a) (cupH 2 2 (pullH 2 fst x) (pullH 2 snd x)))
              ∙ cong₂ (plusH 4) (pair-second 4 N.u)
                (pull-cup 2 2 pair-backward (pullH 2 fst x) (pullH 2 snd x)
                  ∙ cong₂ (cupH 2 2) (pair-first 2 N.x) (pair-second 2 N.x)))
        product-b : pullH 5 product-multiply N.w ≡ plusH 5 (pullH 5 fst N.w) (pullH 5 snd N.w)
        product-b = multiply-pull 5 N.w ∙ cong (pullH 5 pair-backward) multiply-b
          ∙ sym (pull-plus 5 pair-backward (pullH 5 fst b) (pullH 5 snd b))
          ∙ cong₂ (plusH 5) (pair-first 5 N.w) (pair-second 5 N.w)
      module C = Coefficients.At product-multiply product-x product-a product-b

    opaque
      value : (v : H 6 Z) → Primitive v
        → pullH 6 axis-a v ≡ Ranks.sq2-ι4 → pullH 6 axis-b v ≡ Ranks.sq1-ι5
        → (f : Core.P → Z) → pullH 2 f x ≡ Core.y → pullH 6 f v ≡ Core.yPow 3
      value v prim at-a at-b f covers = sym (value-pull f v)
        ∙ C.value (product-class v) (product-primitive v prim)
          (pull-comp 6 Restriction.inc-a backward v ∙ at-a)
          (pull-comp 6 Restriction.inc-b backward v ∙ at-b)
          (λ z → forward (f z)) (sym (pull-comp 2 f forward N.x) ∙ covers)

      section-value : (v : H 6 Z) → Primitive v
        → pullH 6 axis-a v ≡ Ranks.sq2-ι4 → pullH 6 axis-b v ≡ Ranks.sq1-ι5
        → pullH 6 section v ≡ Core.yPow 3
      section-value v prim at-a at-b = value v prim at-a at-b section section-bottom

    -- The actual fiber map only has to preserve the three cohomology
    -- coordinates. No comparison with an inverse-equivalence map is needed.
    module Fiber (r : FiberCoordinates.Fiber → Z)
      (bottom : pullH 2 r x ≡ zeroH 2)
      (middle : pullH 4 r a ≡ pullH 4 fst (Core.ι 4))
      (last : pullH 5 r b ≡ pullH 5 snd (Core.ι 5)) where
      private
        product-r : FiberCoordinates.Fiber → G
        product-r z = forward (r z)
        product-bottom : pullH 2 product-r N.x ≡ zeroH 2
        product-bottom = sym (pull-comp 2 r forward N.x) ∙ bottom
        product-middle : pullH 4 product-r N.u ≡ pullH 4 fst (Core.ι 4)
        product-middle = sym (pull-comp 4 r forward N.u) ∙ middle
        product-last : pullH 5 product-r N.w ≡ pullH 5 snd (Core.ι 5)
        product-last = sym (pull-comp 5 r forward N.w) ∙ last

      opaque
        coordinates : (v : H 6 Z) → pullH 6 r v ≡ FiberCoordinates.fiber-value
          → PT.∥ Restriction.FiberCoordinates (product-class v) ∥₁
        coordinates v restricted = FiberCoordinates.At.fiber-coordinates
          product-r product-bottom product-middle product-last (product-class v)
          (value-pull r v ∙ restricted)

        from-fiber : (v : H 6 Z) → Primitive v → pullH 6 r v ≡ FiberCoordinates.fiber-value
          → (f : Core.P → Z) → pullH 2 f x ≡ Core.y → pullH 6 f v ≡ Core.yPow 3
        from-fiber v prim restricted f covers = sym (value-pull f v)
          ∙ cong (pullH 6 (λ z → forward (f z)))
            (C.normal-from-coordinates (product-class v) (product-primitive v prim) (coordinates v restricted))
          ∙ Coefficients.normal-on-cover (λ z → forward (f z))
            (sym (pull-comp 2 f forward N.x) ∙ covers)

        section-from-fiber : (v : H 6 Z) → Primitive v → pullH 6 r v ≡ FiberCoordinates.fiber-value
          → pullH 6 section v ≡ Core.yPow 3
        section-from-fiber v prim restricted = from-fiber v prim restricted section section-bottom
