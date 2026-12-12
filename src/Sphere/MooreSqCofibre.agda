{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqCofibre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.Sn
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp using (Susp∙)
open import Cubical.HITs.Wedge using (_⋁∙ₗ_; cofibConst-⋁-Iso)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Sphere.Moore using (M₄; M₄∙; deg2; M3-H⁶-zero)
open import Sphere.MooreTwo using (M′; deg2₃∙; twoM₄)
open import Sphere.Steenrod.Base using (Sq; Sq-nat)

-- The positive-degree part of the cofibre LES used below.
module CofibreRestriction {A B : Type₀} (G : AbGroup ℓ-zero) (f : A → B) where
  private
    module V = MV G Unit B A (λ _ → tt) f

  opaque
    restriction-shape : (n : ℕ) (x : coHom (suc n) G (cofib f))
      → fst (V.i (suc n)) x
       ≡ (0ₕ (suc n) , coHomFun (suc n) inr x)
    restriction-shape n x = ΣPathP
      (sym (snd (isContr-Hⁿ⁺¹[Unit,G] {G = G} n)
        (fst (fst (V.i (suc n)) x))) , right n x)
      where
      right : (n : ℕ) (x : coHom (suc n) G (cofib f))
        → snd (fst (V.i (suc n)) x) ≡ coHomFun (suc n) inr x
      right n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

    restriction-kernel-zero : (n : ℕ)
      → ((y : coHom n G A) → y ≡ 0ₕ n)
      → (x : coHom (suc n) G (cofib f))
      → coHomFun (suc n) inr x ≡ 0ₕ (suc n)
      → x ≡ 0ₕ (suc n)
    restriction-kernel-zero n vanish x p = PT.rec (ST.squash₂ _ _)
      (λ { (y , e) → sym e ∙ cong (fst (V.d n)) (vanish y)
                              ∙ IsGroupHom.pres1 (snd (V.d n)) })
      (V.Ker-i⊂Im-d n x
        (restriction-shape n x ∙ cong (0ₕ (suc n) ,_) p))

    restriction-mono : (n : ℕ)
      → ((y : coHom n G A) → y ≡ 0ₕ n)
      → (x y : coHom (suc n) G (cofib f))
      → coHomFun (suc n) inr x ≡ coHomFun (suc n) inr y → x ≡ y
    restriction-mono n vanish x y = isInjective→isMono
      (coHomHom {G = G} (suc n) inr) (restriction-kernel-zero n vanish)

opaque
  M₄-H³-zero : (G : AbGroup ℓ-zero) (x : coHom 3 G M₄) → x ≡ 0ₕ 3
  M₄-H³-zero G x = CofibreRestriction.restriction-kernel-zero G deg2 2
    sphere-two-zero x (sphere-three-zero (coHomFun 3 inr x))
    where
    sphere-two-zero : (y : coHom 2 G (S₊ 4)) → y ≡ 0ₕ 2
    sphere-two-zero y = isContr→isProp
      (isOfHLevelRetractFromIso 0
        (equivToIso (fst (Hⁿ[Sᵐ⁺ⁿ,G]≅0 G 1 1))) isContrUnit*) y (0ₕ 2)
    sphere-three-zero : (y : coHom 3 G (S₊ 4)) → y ≡ 0ₕ 3
    sphere-three-zero y = isContr→isProp
      (isOfHLevelRetractFromIso 0
        (equivToIso (fst (Hⁿ[Sᵐ⁺ⁿ,G]≅0 G 2 0))) isContrUnit*) y (0ₕ 3)

  -- The dimension-four vanishing in the supplied proof, directly from LES.
  M′-H⁵-zero : (G : AbGroup ℓ-zero) (x : coHom 5 G M′) → x ≡ 0ₕ 5
  M′-H⁵-zero G x = CofibreRestriction.restriction-kernel-zero G (fst deg2₃∙) 4
    (λ y → sym (snd (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G 2 0) y)) x
    (sym (snd (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G 2 1) (coHomFun 5 inr x)))

K : Type₀
K = cofib (fst twoM₄)

K∙ : Pointed₀
K∙ = cofib∙ (fst twoM₄)

K-incl : M₄ → K
K-incl = inr

opaque
  K-null-splitting : twoM₄ ≡ const∙ M₄∙ M₄∙
    → K∙ ≃∙ (Susp∙ M₄ ⋁∙ₗ M₄∙)
  K-null-splitting h = subst
    (λ f → cofib∙ (fst f) ≃∙ (Susp∙ M₄ ⋁∙ₗ M₄∙)) (sym h)
    (isoToEquiv (cofibConst-⋁-Iso {A = M₄∙} {B = M₄∙}) , refl)

  K-H⁴-restriction-mono : (x y : coHom 4 ℤ/2 K)
    → coHomFun 4 K-incl x ≡ coHomFun 4 K-incl y → x ≡ y
  K-H⁴-restriction-mono = CofibreRestriction.restriction-mono
    ℤ/2 (fst twoM₄) 3 (M₄-H³-zero ℤ/2)

-- If the attaching map is null, collapse its suspension summand.
-- The cofibre recursor is the projection in the constant-cofibre splitting.
null-retraction : twoM₄ ≡ const∙ M₄∙ M₄∙ → K → M₄
null-retraction h (inl _) = pt M₄∙
null-retraction h (inr x) = x
null-retraction h (push a i) = fst (h (~ i)) a

opaque
  null-retraction-section : (h : twoM₄ ≡ const∙ M₄∙ M₄∙)
    (x : coHom 4 ℤ/2 M₄)
    → coHomFun 4 K-incl (coHomFun 4 (null-retraction h) x) ≡ x
  null-retraction-section h = ST.elim
    (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

  null-H⁴-pulled-back : (h : twoM₄ ≡ const∙ M₄∙ M₄∙)
    (x : coHom 4 ℤ/2 K)
    → x ≡ coHomFun 4 (null-retraction h) (coHomFun 4 K-incl x)
  null-H⁴-pulled-back h x = K-H⁴-restriction-mono x _
    (sym (null-retraction-section h (coHomFun 4 K-incl x)))

  -- Step (1), with the equivalent LES formulation of the wedge splitting.
  -- The existing H⁶(M₄)=0 avoids an unnecessary suspension transport here.
  null-Sq²-zero : twoM₄ ≡ const∙ M₄∙ M₄∙
    → (x : coHom 4 ℤ/2 K) → Sq {n = 4} 2 x ≡ 0ₕ 6
  null-Sq²-zero h x = cong (Sq {n = 4} 2) (null-H⁴-pulled-back h x)
    ∙ sym (Sq-nat (null-retraction h) {n = 4} 2 (coHomFun 4 K-incl x))
    ∙ cong (coHomFun 6 (null-retraction h))
        (M3-H⁶-zero ℤ/2 (Sq {n = 4} 2 (coHomFun 4 K-incl x)))
    ∙ IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} 6 (null-retraction h)))

  merely-null-Sq²-zero : PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁
    → (x : coHom 4 ℤ/2 K) → Sq {n = 4} 2 x ≡ 0ₕ 6
  merely-null-Sq²-zero h x = PT.rec (ST.squash₂ _ _)
    (λ p → null-Sq²-zero p x) h

  -- Step (3) isolated from the still-required nonzero square in step (2).
  twoM₄-nonnull-from-Sq² : (x : coHom 4 ℤ/2 K)
    → (Sq {n = 4} 2 x ≡ 0ₕ 6 → ⊥)
    → PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁ → ⊥
  twoM₄-nonnull-from-Sq² x nonzero h = nonzero (merely-null-Sq²-zero h x)
