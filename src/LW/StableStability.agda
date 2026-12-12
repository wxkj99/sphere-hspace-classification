{-# OPTIONS --safe --lossy-unification #-}
open import Cubical.Foundations.Prelude
open import LW.AdemParameters using (ZeroOne)

module LW.StableStability (z₁ : ZeroOne ℓ-zero) where

open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.S1
open import Cubical.HITs.Susp
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed ; 0ₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (isContr-Hᵐ⁺ⁿ[Sⁿ,G])
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.StableAlgebra
open import LW.StableCircle
open import LW.StableOperation
open import LW.StableTotal z₁ using (square-raise)
open import Sphere.WhiteheadSquareAxioms using (σ ; suspend-class ; suspend-forget ; StabilityLaw)
open import Sphere.NatLemmas using (+'-suc')
open PlusBis

opaque
  s-square : cupH 1 1 s s ≡ 0ₕ 2
  s-square = sym (snd (isContr-Hᵐ⁺ⁿ[Sⁿ,G] ℤ/2 0 0) (cupH 1 1 s s))

  external-s-square : (W : Type₀)
    → cupH 1 1 (pullH {W = S¹ × W} 1 fst s) (pullH 1 fst s) ≡ 0ₕ 2
  external-s-square W = sym (pull-cup 1 1 fst s s)
    ∙ cong (pullH 2 fst) s-square

  circle-square : (n i : ℕ) (p : i ≤ n) {W : Type₀} (x : H n W)
    → SqH (suc n) i (≤-trans p (≤-suc ≤-refl)) (circle-class n x)
      ≡ subst (λ d → H d (S¹ × W)) (+'-suc' i n)
        (circle-class (i +' n) (SqH n i p x))
  circle-square n i p {W = W} x =
    cong (SqH (suc n) i (≤-trans p (≤-suc ≤-refl))) (cross-formula n x)
    ∙ square-raise n i p (pullH 1 fst s) (external-s-square W) (pullH n snd x)
    ∙ cong (subst (λ d → H d (S¹ × W)) (+'-suc' i n))
        (cong (raise (i +' n) (pullH 1 fst s)) (sym (SqH-natural n i p snd x))
          ∙ sym (cross-formula (i +' n) (SqH n i p x)))

  pull-subst : {W V : Type₀} (n m : ℕ) (p : n ≡ m) (f : W → V) (a : H n V)
    → pullH m f (subst (λ d → H d V) p a)
      ≡ subst (λ d → H d W) p (pullH n f a)
  pull-subst n = J> λ f a → cong (pullH n f) (transportRefl a)
    ∙ sym (transportRefl (pullH n f a))

  quotient-injective-at : (n m : ℕ) → suc n ≡ m → (Z : Pointed₀)
    → (a b : H m (Susp (typ Z)))
    → pullH m (q Z) a ≡ pullH m (q Z) b → a ≡ b
  quotient-injective-at n = J> quotient-injective n

  quotient-square-suspension : (n i : ℕ) (p : i ≤ n) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → pullH (suc (i +' n)) (q Z) (suspend-class (i +' n) (SqH n i p (ST.map fst x)))
      ≡ circle-class (i +' n) (SqH n i p (ST.map fst x))
  quotient-square-suspension n i p Z x =
    cong (pullH (suc (i +' n)) (q Z) ∘ suspend-class (i +' n))
      (sym (SqRed-forget n i p x))
    ∙ cong (pullH (suc (i +' n)) (q Z)) (suspend-forget (i +' n) Z (SqRed n i p x))
    ∙ quotient-suspension (i +' n) Z (SqRed n i p x)
    ∙ cong (circle-class (i +' n)) (SqRed-forget n i p x)

  -- Exactly the ordinary stability argument accepted by SqAxioms-intro.
  stable : (n i : ℕ) (p : i ≤ n) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → SqH {Z = Susp (typ Z)} (suc n) i (≤-trans p (≤-suc ≤-refl)) (ST.map fst (σ n Z x))
      ≡ subst (λ k → H k (Susp (typ Z))) (+'-suc' i n)
        (suspend-class (i +' n) (SqH {Z = typ Z} n i p (ST.map fst x)))
  stable n i p Z x =
    quotient-injective-at (i +' n) (i +' suc n) (+'-suc' i n) Z lhs rhs
      (SqH-natural (suc n) i (≤-trans p (≤-suc ≤-refl)) (q Z) (ST.map fst (σ n Z x))
        ∙ cong (SqH (suc n) i (≤-trans p (≤-suc ≤-refl))) (quotient-suspension n Z x)
        ∙ circle-square n i p (ST.map fst x)
        ∙ sym (pull-subst (suc (i +' n)) (i +' suc n) (+'-suc' i n) (q Z)
            (suspend-class (i +' n) (SqH n i p (ST.map fst x)))
        ∙ cong (subst (λ d → H d (S¹ × typ Z)) (+'-suc' i n))
            (quotient-square-suspension n i p Z x)))
    where
    lhs : H (i +' suc n) (Susp (typ Z))
    lhs = SqH (suc n) i (≤-trans p (≤-suc ≤-refl)) (ST.map fst (σ n Z x))
    rhs : H (i +' suc n) (Susp (typ Z))
    rhs = subst (λ d → H d (Susp (typ Z))) (+'-suc' i n)
      (suspend-class (i +' n) (SqH n i p (ST.map fst x)))

opaque
  unfolding StabilityLaw
  stable-law : StabilityLaw (λ {Z} → SqH {Z = Z})
  stable-law = stable
