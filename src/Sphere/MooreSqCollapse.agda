{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqCollapse where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv using (equivToIso)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.S2 using (S²∙)
open import Cubical.HITs.Pushout using (inl; inr)
open import Cubical.HITs.SmashProduct
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Sphere.MooreSqProduct using (RP²∙; top-product)
open import Sphere.MooreSqTop using
  (collapse; collapse∙; left-collapse; smash-collapse;
   sphere-top-nonzero; top-product-nonzero-from-collapse)
open import Sphere.MooreSqTopQuotient using
  (coHomFun-compose; coHomFun-smash-cong)
open import Sphere.MooreSqCollapseRetraction public

-- The argument is uniform in the second smash factor and in the degree.
-- In particular this also supplies the reduced-cohomology interface.
collapse-smash∙ : ∀ {ℓ} (X : Pointed ℓ)
  → (RP²∙ ⋀∙ X) →∙ (S²∙ ⋀∙ X)
collapse-smash∙ X = collapse∙ ⋀→∙ idfun∙ X

opaque
  collapse-smash-maps-injective : ∀ {ℓ} (X : Pointed ℓ) (n : ℕ)
    (f g : S²∙ ⋀ X → EM ℤ/2 n)
    → f ∘ fst (collapse-smash∙ X) ≡ g ∘ fst (collapse-smash∙ X)
    → f ≡ g
  collapse-smash-maps-injective X n f g p =
    ⋀→Homogeneous≡
      (λ y → sym (isHomogeneousEM n (f (inl tt))) ∙ isHomogeneousEM n y)
      (λ s x → funExt⁻
        (sym (R.retract-collapse (λ z → f (inr (z , x))))
         ∙ cong (λ h → R.retract (λ a → h (inr (a , x)))) p
         ∙ R.retract-collapse (λ z → g (inr (z , x)))) s)
    where
    module R = Retraction (symConst-ℤ/2 n)

  collapse-smash-pointed-maps-injective : ∀ {ℓ} (X : Pointed ℓ) (n : ℕ)
    (f g : (S²∙ ⋀∙ X) →∙ EM∙ ℤ/2 n)
    → f ∘∙ collapse-smash∙ X ≡ g ∘∙ collapse-smash∙ X
    → f ≡ g
  collapse-smash-pointed-maps-injective X n f g p =
    →∙Homogeneous≡ (isHomogeneousEM n)
      (collapse-smash-maps-injective X n (fst f) (fst g) (cong fst p))

  -- Extracting a representative homotopy is done only under PT.rec into
  -- an equality of set-truncated classes.  No choice principle is used.
  collapse-smash-cohom-injective : ∀ {ℓ} (X : Pointed ℓ) (n : ℕ)
    (u v : coHom n ℤ/2 (S²∙ ⋀ X))
    → coHomFun {G = ℤ/2} n (fst (collapse-smash∙ X)) u
      ≡ coHomFun {G = ℤ/2} n (fst (collapse-smash∙ X)) v
    → u ≡ v
  collapse-smash-cohom-injective X n = ST.elim2
    (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
    (λ f g p → PT.rec (ST.squash₂ _ _)
      (λ h → cong ST.∣_∣₂ (collapse-smash-maps-injective X n f g h))
      (Iso.fun ST.PathIdTrunc₀Iso p))

  collapse-smash-cohomRed-injective : ∀ {ℓ} (X : Pointed ℓ) (n : ℕ)
    (u v : coHomRed n ℤ/2 (S²∙ ⋀∙ X))
    → coHomFun∙ {G = ℤ/2} n (collapse-smash∙ X) u
      ≡ coHomFun∙ {G = ℤ/2} n (collapse-smash∙ X) v
    → u ≡ v
  collapse-smash-cohomRed-injective X n = ST.elim2
    (λ _ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _))
    (λ f g p → PT.rec (ST.squash₂ _ _)
      (λ h → cong ST.∣_∣₂ (collapse-smash-pointed-maps-injective X n f g h))
      (Iso.fun ST.PathIdTrunc₀Iso p))

  collapse-smash-kernel-zero : ∀ {ℓ} (X : Pointed ℓ) (n : ℕ)
    (u : coHom n ℤ/2 (S²∙ ⋀ X))
    → coHomFun {G = ℤ/2} n (fst (collapse-smash∙ X)) u ≡ 0ₕ n
    → u ≡ 0ₕ n
  collapse-smash-kernel-zero X n u =
    collapse-smash-cohom-injective X n u (0ₕ n)

  collapse-smash-reduced-kernel-zero : ∀ {ℓ} (X : Pointed ℓ) (n : ℕ)
    (u : coHomRed n ℤ/2 (S²∙ ⋀∙ X))
    → coHomFun∙ {G = ℤ/2} n (collapse-smash∙ X) u ≡ 0ₕ∙ n
    → u ≡ 0ₕ∙ n
  collapse-smash-reduced-kernel-zero X n u p =
    collapse-smash-cohomRed-injective X n u (0ₕ∙ n)
      (p ∙ sym (cong ST.∣_∣₂
        (→∙Homogeneous≡ (isHomogeneousEM n) refl)))

private
  right-collapse : S²∙ ⋀ RP²∙ → S²∙ ⋀ S²∙
  right-collapse = idfun∙ S²∙ ⋀→ collapse∙

opaque
  -- The same symmetry square as in MooreSqTop, now without a quotient
  -- compatibility hypothesis.  Its cohomology comparison includes the
  -- smash relation coherences via coHomFun-smash-cong.
  right-collapse-kernel-zero-checked :
    (u : coHom 4 ℤ/2 (S²∙ ⋀ S²∙))
    → coHomFun {G = ℤ/2} 4 right-collapse u ≡ 0ₕ 4 → u ≡ 0ₕ 4
  right-collapse-kernel-zero-checked u p =
    isoFunInjective (equivToIso (fst (coHomEquiv {G = ℤ/2} 4
      (⋀CommIso {A = S²∙} {B = S²∙})))) u (0ₕ 4)
      (collapse-smash-kernel-zero S²∙ 4
        (coHomFun {G = ℤ/2} 4 swap-target u) left-zero)
    where
    swap-source : RP²∙ ⋀ S²∙ → S²∙ ⋀ RP²∙
    swap-source = ⋀comm→
    swap-target : S²∙ ⋀ S²∙ → S²∙ ⋀ S²∙
    swap-target = ⋀comm→

    left-zero : coHomFun {G = ℤ/2} 4 (left-collapse S²∙)
      (coHomFun {G = ℤ/2} 4 swap-target u) ≡ 0ₕ 4
    left-zero = coHomFun-compose 4 (left-collapse S²∙) swap-target u
      ∙ coHomFun-smash-cong 4 (swap-target ∘ left-collapse S²∙)
          (right-collapse ∘ swap-source) (λ _ _ → refl) u
      ∙ sym (coHomFun-compose 4 swap-source right-collapse u)
      ∙ cong (coHomFun {G = ℤ/2} 4 swap-source) p

  smash-collapse-kernel-zero-checked :
    (u : coHom 4 ℤ/2 (S²∙ ⋀ S²∙))
    → coHomFun {G = ℤ/2} 4 smash-collapse u ≡ 0ₕ 4 → u ≡ 0ₕ 4
  smash-collapse-kernel-zero-checked u p = right-collapse-kernel-zero-checked u
    (collapse-smash-kernel-zero RP²∙ 4
      (coHomFun {G = ℤ/2} 4 right-collapse u)
      (coHomFun-compose 4 (left-collapse RP²∙) right-collapse u
       ∙ coHomFun-smash-cong 4 (right-collapse ∘ left-collapse RP²∙)
           smash-collapse (λ _ _ → refl) u ∙ p))

  -- Unconditional consumer: this replaces the two CollapseQuotientβ
  -- inputs of top-product-nonzero-from-quotient-β.
  top-product-nonzero : top-product ≡ 0ₕ 4 → ⊥
  top-product-nonzero = top-product-nonzero-from-collapse
    sphere-top-nonzero smash-collapse-kernel-zero-checked
