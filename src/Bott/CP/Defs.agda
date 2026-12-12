{-# OPTIONS --safe --cubical #-}
module Bott.CP.Defs where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Functions.Embedding using (isEmbedding)
open import Cubical.Functions.Surjection
open import Cubical.HITs.S1 as Circle using (S¹; base; intLoop; intLoop-hom; isGroupoidS¹; ΩS¹Isoℤ; isConnectedS¹)
import Cubical.HITs.EilenbergMacLane1 as EM1
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Join as Join
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (ΩEM₁Iso; Iso-EM-ΩEM+1)

-- A concrete comparison, rather than assuming that K(Z,1) is the circle.
EM1→Circle : EM ℤAbGroup 1 → S¹
EM1→Circle = EM1.rec' ℤGroup isGroupoidS¹ base intLoop
  (λ g h → sym (intLoop-hom g h))

private
  loopsEM1 : Iso (Path (EM ℤAbGroup 1) EM1.embase EM1.embase) (Path S¹ base base)
  loopsEM1 = compIso (ΩEM₁Iso ℤGroup) (invIso ΩS¹Isoℤ)

  loopsEM1-agree : Iso.fun loopsEM1 ≡ cong EM1→Circle
  loopsEM1-agree = funExt λ p → cong (cong EM1→Circle) (Iso.ret (ΩEM₁Iso ℤGroup) p)

  EM1→Circle-embedding : isEmbedding EM1→Circle
  EM1→Circle-embedding = EM1.elimProp2 ℤGroup
    (λ x y → isPropIsEquiv (cong EM1→Circle))
    (subst isEquiv loopsEM1-agree (isoToIsEquiv loopsEM1))

EM1≃Circle : EM ℤAbGroup 1 ≃ S¹
EM1≃Circle = EM1→Circle , isEmbedding×isSurjection→isEquiv
  (EM1→Circle-embedding , λ s → PT.map (λ p → EM1.embase , p) (isConnectedS¹ s))

Kℤ2 : Type₀
Kℤ2 = EM ℤAbGroup 2

e : Kℤ2
e = 0ₖ {G = ℤAbGroup} 2

-- The universal principal circle bundle, including all action coherences.
T : Kℤ2 → Type₀
T x = e ≡ x

T-base≃S¹ : T e ≃ S¹
T-base≃S¹ = compEquiv (isoToEquiv (invIso (Iso-EM-ΩEM+1 {G = ℤAbGroup} 1))) EM1≃Circle

universalTotal-isContr : isContr (Σ Kℤ2 T)
universalTotal-isContr = isContrSingl e

-- The (n+1)-fold fiberwise join is the coherent diagonal circle action.
J : ℕ → Kℤ2 → Type₀
J zero x = T x
J (suc n) x = Join.join (J n x) (T x)

OddSphere : ℕ → Type₀
OddSphere zero = S¹
OddSphere (suc n) = Join.join (OddSphere n) S¹

J-base≃OddSphere : (n : ℕ) → J n e ≃ OddSphere n
J-base≃OddSphere zero = T-base≃S¹
J-base≃OddSphere (suc n) = isoToEquiv
  (Join.Iso→joinIso (equivToIso (J-base≃OddSphere n)) (equivToIso T-base≃S¹))

-- The Borel quotient is the total space of this family over BS¹.
CP : ℕ → Type₀
CP n = Σ Kℤ2 (J n)

projection : (n : ℕ) → CP n → Kℤ2
projection n = fst

fiber≃OddSphere : (n : ℕ) → fiber (projection n) e ≃ OddSphere n
fiber≃OddSphere n = compEquiv (invEquiv (fiberProjEquiv Kℤ2 (J n) e)) (J-base≃OddSphere n)

hopfFiber : (n : ℕ) → J n e → CP n
hopfFiber n u = e , u

hopf : (n : ℕ) → OddSphere n → CP n
hopf n s = hopfFiber n (invEq (J-base≃OddSphere n) s)

include : (n : ℕ) → CP n → CP (suc n)
include n (x , u) = x , Join.inl u

include-over-base : (n : ℕ) (z : CP n) → projection (suc n) (include n z) ≡ projection n z
include-over-base n z = refl

-- This is equivariance in the family encoding: every path in BS¹,
-- not just a chosen generating loop, commutes with the inclusion.
include-equivariant : (n : ℕ) {x y : Kℤ2} (p : x ≡ y) (u : J n x)
  → subst (J (suc n)) p (Join.inl u) ≡ Join.inl (subst (J n) p u)
include-equivariant n = substCommSlice (J n) (J (suc n)) (λ _ → Join.inl)

sphereInclude : (n : ℕ) → OddSphere n → OddSphere (suc n)
sphereInclude n = Join.inl

sphereInclude-comparison : (n : ℕ) (u : J n e)
  → equivFun (J-base≃OddSphere (suc n)) (Join.inl u)
    ≡ sphereInclude n (equivFun (J-base≃OddSphere n) u)
sphereInclude-comparison n u = refl

-- Monodromy is the underlying action. Its higher coherences are supplied
-- by J itself (a family on BS¹), not postulated action laws.
circleAction : (n : ℕ) → S¹ → OddSphere n → OddSphere n
circleAction n s u = equivFun (J-base≃OddSphere n)
  (subst (J n) (invEq T-base≃S¹ s) (invEq (J-base≃OddSphere n) u))

CP0-isContr : isContr (CP zero)
CP0-isContr = universalTotal-isContr
