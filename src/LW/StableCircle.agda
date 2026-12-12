{-# OPTIONS --safe --lossy-unification #-}
module LW.StableCircle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.S1 as Circle
open import Cubical.HITs.Susp
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.CupProduct using
  (1ₖ ; 1ₖ-⌣ₖ ; EM→ΩEM+1-distr⌣ₖ0n)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHomRed ; coHom≅coHomRed)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.CohBase
open import LW.StableAlgebra using (raise)
open import Sphere.WhiteheadSquareAxioms using (σ ; σIso ; σ-formula ; suspend-class ; suspend-representative ; suspend-forget)

private
  variable
    ℓ : Level
    W : Type ℓ

s-representative : S¹ → EM ℤ/2 1
s-representative base = 0ₖ 1
s-representative (loop j) = EM→ΩEM+1 0 (1ₖ {G'' = ℤ/2Ring}) j

s : H 1 S¹
s = ∣ s-representative ∣₂

circle-suspend : (n : ℕ) → EM ℤ/2 n → S¹ → EM ℤ/2 (suc n)
circle-suspend n a base = 0ₖ (suc n)
circle-suspend n a (loop j) = EM→ΩEM+1 n a j

circle-class : (n : ℕ) → H n W → H (suc n) (S¹ × W)
circle-class n = ST.map (λ f tw → circle-suspend n (f (snd tw)) (fst tw))

raiseEM : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 n → EM ℤ/2 (suc n)
raiseEM zero = ⌣ₖ₂ {n = 1} {m = zero}
raiseEM (suc n) = ⌣ₖ₂ {n = 1} {m = suc n}

circle-cup-base : (n : ℕ) (a : EM ℤ/2 n)
  → 0ₖ (suc n) ≡ raiseEM n (0ₖ 1) a
circle-cup-base zero a = refl
circle-cup-base (suc n) a = refl

opaque
  circle-cup-loop : (n : ℕ) (a : EM ℤ/2 n)
    → Square (EM→ΩEM+1 n a) (λ j → raiseEM n (s-representative (loop j)) a)
        (circle-cup-base n a) (circle-cup-base n a)
  circle-cup-loop zero a = cong (EM→ΩEM+1 zero)
    (sym (1ₖ-⌣ₖ {G'' = ℤ/2Ring} zero a))
  circle-cup-loop (suc n) a = cong (EM→ΩEM+1 (suc n))
    (sym (1ₖ-⌣ₖ {G'' = ℤ/2Ring} (suc n) a))
    ∙ EM→ΩEM+1-distr⌣ₖ0n {G'' = ℤ/2Ring} n (1ₖ {G'' = ℤ/2Ring}) a

  circle-cup : (n : ℕ) (a : EM ℤ/2 n) (t : S¹)
    → circle-suspend n a t ≡ raiseEM n (s-representative t) a
  circle-cup n a base = circle-cup-base n a
  circle-cup n a (loop j) k = circle-cup-loop n a k j

  cross-formula : (n : ℕ) (x : H n W)
    → circle-class n x ≡ raise n (pullH 1 fst s) (pullH n snd x)
  cross-formula zero = ST.elim (λ _ → isSetPathImplicit)
    (λ f → cong ∣_∣₂ (funExt (λ tw → circle-cup zero (f (snd tw)) (fst tw))))
  cross-formula (suc n) = ST.elim (λ _ → isSetPathImplicit)
    (λ f → cong ∣_∣₂ (funExt (λ tw → circle-cup (suc n) (f (snd tw)) (fst tw))))

-- The quotient map written in the unreduced suspension model. The loop
-- merid z · (merid pt)^-1 collapses the two axes of S¹ × Z.
q : (Z : Pointed₀) → S¹ × typ Z → Susp (typ Z)
q Z (base , z) = north
q Z (loop j , z) = (merid z ∙ sym (merid (pt Z))) j

opaque
  quotient-loop : (n : ℕ) (Z : Pointed₀) (f : Z →∙ EM∙ ℤ/2 n) (z : typ Z)
    → cong (suspend-representative n (fst f)) (merid z ∙ sym (merid (pt Z)))
      ≡ EM→ΩEM+1 n (fst f z)
  quotient-loop n Z f z = cong-∙ (suspend-representative n (fst f))
      (merid z) (sym (merid (pt Z)))
    ∙ cong (EM→ΩEM+1 n (fst f z) ∙_)
        (cong sym (cong (EM→ΩEM+1 n) (snd f) ∙ EM→ΩEM+1-0ₖ n))
    ∙ sym (rUnit (EM→ΩEM+1 n (fst f z)))

  quotient-representative : (n : ℕ) (Z : Pointed₀) (f : Z →∙ EM∙ ℤ/2 n)
    (tw : S¹ × typ Z)
    → suspend-representative n (fst f) (q Z tw)
      ≡ circle-suspend n (fst f (snd tw)) (fst tw)
  quotient-representative n Z f (base , z) = refl
  quotient-representative n Z f (loop j , z) k = quotient-loop n Z f z k j

  quotient-suspension : (n : ℕ) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → pullH (suc n) (q Z) (ST.map fst (σ n Z x)) ≡ circle-class n (ST.map fst x)
  quotient-suspension n Z x =
    cong (pullH (suc n) (q Z)) (sym (suspend-forget n Z x))
    ∙ ST.elim {A = Z →∙ EM∙ ℤ/2 n}
        {B = λ y → pullH (suc n) (q Z) (suspend-class n (ST.map fst y))
          ≡ circle-class n (ST.map fst y)}
        (λ y → isSetPathImplicit)
        (λ f → cong ∣_∣₂ (funExt (quotient-representative n Z f))) x

-- Integration over the circle: the second coordinate of its function-space
-- isomorphism, evaluated pointwise on the other factor.
circle-coefficient : (n : ℕ) → H (suc n) (S¹ × W) → H n W
circle-coefficient n = ST.map (λ f w → ΩEM+1→EM-gen n (f (base , w))
  (λ j → f (loop j , w)))

opaque
  circle-coefficient-section : (n : ℕ) (x : H n W)
    → circle-coefficient n (circle-class n x) ≡ x
  circle-coefficient-section n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → ΩEM+1-gen→EM-0ₖ n (EM→ΩEM+1 n (f w))
      ∙ Iso.ret (Iso-EM-ΩEM+1 n) (f w))

suspensionIso : (n : ℕ) (Z : Pointed₀)
  → Iso (coHomRed n ℤ/2 Z) (H (suc n) (Susp (typ Z)))
suspensionIso n Z = compIso (σIso n Z)
  (invIso (equivToIso (fst (coHom≅coHomRed n ℤ/2 (Susp∙ (typ Z))))))

opaque
  suspensionIso-β : (n : ℕ) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → ST.map fst (σ n Z x) ≡ Iso.fun (suspensionIso n Z) x
  suspensionIso-β n Z x = cong (ST.map fst) (σ-formula n Z x)

  quotient-retraction : (n : ℕ) (Z : Pointed₀) (a : H (suc n) (Susp (typ Z)))
    → suspend-class n (circle-coefficient n (pullH (suc n) (q Z) a)) ≡ a
  quotient-retraction n Z a =
    cong (suspend-class n)
      (cong (circle-coefficient n ∘ pullH (suc n) (q Z)) (sym xa-path)
        ∙ cong (circle-coefficient n) (quotient-suspension n Z xa)
        ∙ circle-coefficient-section n (ST.map fst xa))
    ∙ suspend-forget n Z xa ∙ xa-path
    where
    xa : coHomRed n ℤ/2 Z
    xa = Iso.inv (suspensionIso n Z) a
    xa-path : ST.map fst (σ n Z xa) ≡ a
    xa-path = suspensionIso-β n Z xa ∙ Iso.sec (suspensionIso n Z) a

  quotient-injective : (n : ℕ) (Z : Pointed₀) (a b : H (suc n) (Susp (typ Z)))
    → pullH (suc n) (q Z) a ≡ pullH (suc n) (q Z) b → a ≡ b
  quotient-injective n Z a b e = sym (quotient-retraction n Z a)
    ∙ cong (suspend-class n ∘ circle-coefficient n) e
    ∙ quotient-retraction n Z b
