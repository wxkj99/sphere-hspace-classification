{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqTopQuotient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Unit
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Susp
open import Cubical.HITs.SmashProduct
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.MorphismProperties using (invGroupEquiv)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Sphere.Steenrod.Properties using (σ; σIso)
open import Sphere.MooreSqStable using (σ-zero)
open import Sphere.MooreSqTopBoundary

opaque
  coHomFun-compose : {A B C : Type₀} (n : ℕ) (f : A → B) (g : B → C)
    (x : coHom n ℤ/2 C)
    → coHomFun {G = ℤ/2} n f (coHomFun {G = ℤ/2} n g x)
     ≡ coHomFun {G = ℤ/2} n (g ∘ f) x
  coHomFun-compose n f g = ST.elim
    (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

  coHomFun-smash-cong : {A B : Pointed₀} {C : Type₀} (n : ℕ)
    (f g : A ⋀ B → C)
    → ((a : typ A) (b : typ B) → f (inr (a , b)) ≡ g (inr (a , b)))
    → (x : coHom n ℤ/2 C)
    → coHomFun {G = ℤ/2} n f x ≡ coHomFun {G = ℤ/2} n g x
  coHomFun-smash-cong n f g pairs = ST.elim
    (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ h → cong ST.∣_∣₂ (⋀→Homogeneous≡
      (λ y → sym (isHomogeneousEM n (h (f (inl tt)))) ∙ isHomogeneousEM n y)
      (λ a b → cong h (pairs a b))))

module QuotientInjection (X : Pointed₀) where
  private
    A∙ = S₊∙ 1 ⋀∙ X
    A = typ A∙
    C = cofib (fst (smash-double X))
    module B = SmashBoundary X

  -- The quotient in the cofibre sequence of degree-two smash id_X.
  quotient : C → Susp A
  quotient (inl tt) = north
  quotient (inr z) = south
  quotient (push z i) = merid z i

  -- Normalizing the south pole gives loops at north on the attaching
  -- paths.  This is a genuine homotopy, not judgmental equality.
  quotient-normalized : C → Susp A
  quotient-normalized (inl tt) = north
  quotient-normalized (inr z) = north
  quotient-normalized (push z i) = (merid z ∙ sym (merid (pt A∙))) i

  opaque
    quotient-normalized≡quotient : quotient-normalized ≡ quotient
    quotient-normalized≡quotient = funExt λ
      { (inl tt) → refl
      ; (inr z) → merid (pt A∙)
      ; (push z i) → λ j →
          compPath-filler (merid z) (sym (merid (pt A∙))) (~ j) i }

  private
    forgetIso : (n : ℕ) (Y : Pointed₀)
      → Iso (coHomRed (suc n) ℤ/2 Y) (coHom (suc n) ℤ/2 (typ Y))
    forgetIso n Y = equivToIso (fst (invGroupEquiv (coHom≅coHomRed n ℤ/2 Y)))

    suspensionIso : Iso (coHomRed 3 ℤ/2 A∙) (coHom 4 ℤ/2 (Susp A))
    suspensionIso = compIso (σIso 3 A∙) (forgetIso 3 (Susp∙ A))

  opaque
    quotient-is-boundary : (y : coHomRed 3 ℤ/2 A∙)
      → coHomFun {G = ℤ/2} 4 quotient (Iso.fun suspensionIso y)
       ≡ B.boundary 3 (ST.map fst y)
    quotient-is-boundary = ST.elim
      (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ f → cong ST.∣_∣₂ (funExt λ
        { (inl tt) → refl ; (inr z) → refl ; (push z i) → refl }))

    quotient-kernel-zero : (x : coHom 4 ℤ/2 (Susp A))
      → coHomFun {G = ℤ/2} 4 quotient x ≡ 0ₕ 4 → x ≡ 0ₕ 4
    quotient-kernel-zero x p = sym (Iso.sec suspensionIso x)
      ∙ cong (Iso.fun suspensionIso) y-zero
      ∙ cong (ST.map fst) (σ-zero 3 A∙)
      where
      y : coHomRed 3 ℤ/2 A∙
      y = Iso.inv suspensionIso x

      underlying-zero : ST.map fst y ≡ 0ₕ 3
      underlying-zero = B.boundary-kernel-zero 2 (ST.map fst y)
        (sym (quotient-is-boundary y)
         ∙ cong (coHomFun {G = ℤ/2} 4 quotient) (Iso.sec suspensionIso x) ∙ p)

      y-zero : y ≡ 0ₕ∙ 3
      y-zero = isoFunInjective (forgetIso 2 A∙) y (0ₕ∙ 3) underlying-zero

    -- Only a map and quotient compatibility are needed.  In particular
    -- no cofibre-smash equivalence is assumed by this final LES criterion.
    comparison-kernel-zero : {Z : Type₀}
      (κ : C → Z) (r : Z → Susp A)
      → r ∘ κ ≡ quotient
      → (x : coHom 4 ℤ/2 (Susp A))
      → coHomFun {G = ℤ/2} 4 r x ≡ 0ₕ 4 → x ≡ 0ₕ 4
    comparison-kernel-zero κ r commute x p = quotient-kernel-zero x
      (cong (λ f → coHomFun {G = ℤ/2} 4 f x) (sym commute)
       ∙ sym (coHomFun-compose 4 κ r x)
       ∙ cong (coHomFun {G = ℤ/2} 4 κ) p)

    comparison-normalized-kernel-zero : {Z : Type₀}
      (κ : C → Z) (r : Z → Susp A)
      → r ∘ κ ≡ quotient-normalized
      → (x : coHom 4 ℤ/2 (Susp A))
      → coHomFun {G = ℤ/2} 4 r x ≡ 0ₕ 4 → x ≡ 0ₕ 4
    comparison-normalized-kernel-zero κ r commute = comparison-kernel-zero κ r
      (commute ∙ quotient-normalized≡quotient)
