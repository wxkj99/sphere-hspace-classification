{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqTopBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Pushout
open import Cubical.HITs.SmashProduct
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Sphere.MooreSqSuspension using (sphere-double; P∙)

-- The degree-two attaching map, smashed with an arbitrary pointed type.
-- In particular X is NOT restricted to spheres: the second collapse in
-- the paper argument needs X = RP², and symmetry does not remove it.
smash-double : (X : Pointed₀) → S₊∙ 1 ⋀∙ X →∙ S₊∙ 1 ⋀∙ X
smash-double X = sphere-double 0 ⋀→∙ idfun∙ X

opaque
  -- On the circle, a double loop in K(ℤ/2,n) contracts.  This is the
  -- chain-level "multiplication by 2 = 0" calculation used by LES.
  circle-double-null : (n : ℕ) (h : S¹ → EM ℤ/2 n) (x : S¹)
    → h (fst (sphere-double 0) x) ≡ h base
  circle-double-null n h base = refl
  circle-double-null n h (loop i) j = contraction j i
    where
    p : Path S¹ base base
    p = refl ∙∙ loop ∙∙ refl
    hp : h base ≡ h base
    hp = cong h p
    contraction : cong h (p ∙ p) ≡ refl
    contraction = cong-∙ h p p
      ∙ cong (hp ∙_) (symConst-ℤ/2 n (h base) hp)
      ∙ rCancel hp

  smash-double-null : (X : Pointed₀) (n : ℕ)
    (h : S₊∙ 1 ⋀ X → EM ℤ/2 n)
    → h ∘ fst (smash-double X) ≡ (λ _ → h (inl tt))
  smash-double-null X n h = ⋀→Homogeneous≡
    (λ y → sym (isHomogeneousEM n (h (inl tt))) ∙ isHomogeneousEM n y)
    (λ x y → circle-double-null n (λ z → h (inr (z , y))) x
      ∙ cong h (sym (push (inr y))))

  smash-double-cohom-zero : (X : Pointed₀) (n : ℕ)
    (x : coHom (suc n) ℤ/2 (S₊∙ 1 ⋀ X))
    → coHomFun {G = ℤ/2} (suc n) (fst (smash-double X)) x ≡ 0ₕ (suc n)
  smash-double-cohom-zero X n =
    ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ h → cong ST.∣_∣₂ (smash-double-null X (suc n) h)
        ∙ cong (coHomFun {G = ℤ/2} (suc n) (λ (_ : S₊∙ 1 ⋀ X) → tt))
          (sym (snd (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n)
            (ST.∣ (λ _ → h (inl tt)) ∣₂))))

module SmashBoundary (X : Pointed₀) where
  private
    A = S₊∙ 1 ⋀ X
    module V = MV ℤ/2 Unit A A (λ _ → tt) (fst (smash-double X))

  boundary : (n : ℕ) → coHom n ℤ/2 A
    → coHom (suc n) ℤ/2 (cofib (fst (smash-double X)))
  boundary n = fst (V.d n)

  opaque
    incoming-zero : (n : ℕ)
      (u : coHom (suc n) ℤ/2 Unit × coHom (suc n) ℤ/2 A)
      → fst (V.Δ (suc n)) u ≡ 0ₕ (suc n)
    incoming-zero n (a , b) =
      cong₂ (_-ₕ_ {n = suc n} {G = ℤ/2})
        (cong (coHomFun {G = ℤ/2} (suc n) (λ (_ : A) → tt))
          (sym (snd (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} n) a)))
        (smash-double-cohom-zero X n b)
      ∙ rCancelₕ (suc n) (0ₕ (suc n))

    boundary-kernel-zero : (n : ℕ) (y : coHom (suc n) ℤ/2 A)
      → boundary (suc n) y ≡ 0ₕ (suc (suc n)) → y ≡ 0ₕ (suc n)
    boundary-kernel-zero n y p = PT.rec (ST.squash₂ _ _)
      (λ { (z , q) → sym q ∙ incoming-zero n z })
      (V.Ker-d⊂Im-Δ (suc n) y p)

    boundary-mono : (n : ℕ) (y z : coHom (suc n) ℤ/2 A)
      → boundary (suc n) y ≡ boundary (suc n) z → y ≡ z
    boundary-mono n y z = isInjective→isMono (V.d (suc n)) (boundary-kernel-zero n)

  -- The geometry interface is exactly cofibre-smash interchange, pointed.
  -- Transporting LES along any such equivalence preserves injectivity.
  -- Identifying this transported boundary with the cellular collapse
  -- additionally needs the quotient-map compatibility of the equivalence.
  module Interchange
    (e : cofib∙ (fst (smash-double X)) ≃∙ (P∙ ⋀∙ X)) where

    transported-boundary : (n : ℕ) → coHom n ℤ/2 A
      → coHom (suc n) ℤ/2 (P∙ ⋀ X)
    transported-boundary n y = coHomFun {G = ℤ/2} (suc n)
      (invEq (fst e)) (boundary n y)

    opaque
      transported-boundary-kernel-zero : (n : ℕ) (y : coHom (suc n) ℤ/2 A)
        → transported-boundary (suc n) y ≡ 0ₕ (suc (suc n))
        → y ≡ 0ₕ (suc n)
      transported-boundary-kernel-zero n y p = boundary-kernel-zero n y
        (isoFunInjective
          (equivToIso (fst (coHomEquiv {G = ℤ/2} (suc (suc n))
            (invIso (equivToIso (fst e))))))
          (boundary (suc n) y) (0ₕ (suc (suc n))) p)

      -- The concrete degree needed by the two smash-collapse factors.
      degree-four-boundary-kernel-zero : (y : coHom 3 ℤ/2 A)
        → transported-boundary 3 y ≡ 0ₕ 4 → y ≡ 0ₕ 3
      degree-four-boundary-kernel-zero = transported-boundary-kernel-zero 2
