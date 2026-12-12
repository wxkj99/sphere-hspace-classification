{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareAxioms where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (coHomRedℤ)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (EM→ΩEM+1)
open import Cubical.Data.Int using (pos)
open import Sphere.NatLemmas using (+'-suc')

open PlusBis

H : ℕ → Type₀ → Type₀
H n Z = coHom n ℤ/2 Z

-- The usual suspension representative.  On reduced classes this is
-- exactly the inverse of the library's suspension isomorphism.
suspend-representative : (n : ℕ) {Z : Type₀}
  → (Z → EM ℤ/2 n) → Susp Z → EM ℤ/2 (suc n)
suspend-representative n f north = 0ₖ (suc n)
suspend-representative n f south = 0ₖ (suc n)
suspend-representative n f (merid z j) = EM→ΩEM+1 n (f z) j

suspend-class : (n : ℕ) {Z : Type₀} → H n Z → H (suc n) (Susp Z)
suspend-class n = ST.map (suspend-representative n)

σIso : (n : ℕ) (Z : Pointed₀)
  → Iso (coHomRed n ℤ/2 Z) (coHomRed (suc n) ℤ/2 (Susp∙ (typ Z)))
σIso n Z = invIso (fst (coHomRedℤ.suspMapIso {G = ℤ/2} (pos n) {A = Z}))

opaque
  σ : (n : ℕ) (Z : Pointed₀)
    → coHomRed n ℤ/2 Z → coHomRed (suc n) ℤ/2 (Susp∙ (typ Z))
  σ n Z = Iso.fun (σIso n Z)

  σ-formula : (n : ℕ) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → σ n Z x ≡ Iso.fun (σIso n Z) x
  σ-formula n Z x = refl

  suspend-forget : (n : ℕ) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → suspend-class n (ST.map fst x) ≡ ST.map fst (σ n Z x)
  suspend-forget n Z = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid a j) → refl }))

SqFamily : Type₁
SqFamily = {Z : Type₀} (n i : ℕ) → i ≤ n → H n Z → H (i +' n) Z

-- Seal law types so record elaboration does not normalize EM cup and
-- addition implementations in high degrees.  These are definitions,
-- not additional assumptions; their eliminators are checked below.
opaque
  TopLaw : SqFamily → Type₁
  TopLaw Q = {Z : Type₀} (n : ℕ) (x : H n Z)
    → Q {Z = Z} n n ≤-refl x ≡ _⌣_ {G'' = ℤ/2Ring} {A = Z} {n = n} {m = n} x x

  StabilityLaw : SqFamily → Type₁
  StabilityLaw Q = (n i : ℕ) (p : i ≤ n) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
    → Q {Z = Susp (typ Z)} (suc n) i (≤-trans p (≤-suc ≤-refl)) (ST.map fst (σ n Z x))
      ≡ subst (λ k → H k (Susp (typ Z))) (+'-suc' i n)
      (suspend-class (i +' n) (Q {Z = typ Z} n i p (ST.map fst x)))

  AdemLaw : SqFamily → Type₁
  AdemLaw Q = {Z : Type₀} (x : H 6 Z)
    → _+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
      (_+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
        (Q {Z = Z} 10 1 (9 , refl) (Q {Z = Z} 6 4 (2 , refl) x))
        (Q {Z = Z} 9 2 (7 , refl) (Q {Z = Z} 6 3 (3 , refl) x)))
      (Q {Z = Z} 7 4 (3 , refl) (Q {Z = Z} 6 1 (5 , refl) x))
      ≡ 0ₕ 11 {G = ℤ/2} {A = Z}

record SqAxioms : Type₁ where
  field
    Sq : SqFamily
    natural : {Y Z : Type₀} (f : Y → Z) (n i : ℕ) (p : i ≤ n) (x : H n Z)
      → coHomFun {G = ℤ/2} (i +' n) f (Sq {Z = Z} n i p x)
        ≡ Sq {Z = Y} n i p (coHomFun {G = ℤ/2} n f x)
    top : TopLaw Sq
    stab : StabilityLaw Sq
    A5 : AdemLaw Sq

module Laws (ops : SqAxioms) where
  open SqAxioms ops
  opaque
    unfolding TopLaw StabilityLaw AdemLaw

    top-at : {Z : Type₀} (n : ℕ) (x : H n Z)
      → Sq {Z = Z} n n ≤-refl x ≡ _⌣_ {G'' = ℤ/2Ring} {A = Z} {n = n} {m = n} x x
    top-at = top

    stab-at : (n i : ℕ) (p : i ≤ n) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
      → Sq {Z = Susp (typ Z)} (suc n) i (≤-trans p (≤-suc ≤-refl)) (ST.map fst (σ n Z x))
        ≡ subst (λ k → H k (Susp (typ Z))) (+'-suc' i n)
          (suspend-class (i +' n) (Sq {Z = typ Z} n i p (ST.map fst x)))
    stab-at = stab

    A5-at : {Z : Type₀} (x : H 6 Z)
      → _+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
          (_+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
            (Sq {Z = Z} 10 1 (9 , refl) (Sq {Z = Z} 6 4 (2 , refl) x))
            (Sq {Z = Z} 9 2 (7 , refl) (Sq {Z = Z} 6 3 (3 , refl) x)))
          (Sq {Z = Z} 7 4 (3 , refl) (Sq {Z = Z} 6 1 (5 , refl) x))
        ≡ 0ₕ 11 {G = ℤ/2} {A = Z}
    A5-at = A5

-- Public constructor for the sealed law types: clients supply exactly
-- the four ordinary laws, without unfolding any implementation helper.
opaque
  unfolding TopLaw StabilityLaw AdemLaw
  SqAxioms-intro : (Q : SqFamily)
    → ({Y Z : Type₀} (f : Y → Z) (n i : ℕ) (p : i ≤ n) (x : H n Z)
      → coHomFun {G = ℤ/2} (i +' n) f (Q {Z = Z} n i p x)
        ≡ Q {Z = Y} n i p (coHomFun {G = ℤ/2} n f x))
    → ({Z : Type₀} (n : ℕ) (x : H n Z)
      → Q {Z = Z} n n ≤-refl x ≡ _⌣_ {G'' = ℤ/2Ring} {A = Z} {n = n} {m = n} x x)
    → ((n i : ℕ) (p : i ≤ n) (Z : Pointed₀) (x : coHomRed n ℤ/2 Z)
      → Q {Z = Susp (typ Z)} (suc n) i (≤-trans p (≤-suc ≤-refl)) (ST.map fst (σ n Z x))
        ≡ subst (λ k → H k (Susp (typ Z))) (+'-suc' i n)
          (suspend-class (i +' n) (Q {Z = typ Z} n i p (ST.map fst x))))
    → ({Z : Type₀} (x : H 6 Z)
      → _+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
          (_+ₕ_ {n = 11} {G = ℤ/2} {A = Z}
            (Q {Z = Z} 10 1 (9 , refl) (Q {Z = Z} 6 4 (2 , refl) x))
            (Q {Z = Z} 9 2 (7 , refl) (Q {Z = Z} 6 3 (3 , refl) x)))
          (Q {Z = Z} 7 4 (3 , refl) (Q {Z = Z} 6 1 (5 , refl) x))
        ≡ 0ₕ 11 {G = ℤ/2} {A = Z})
    → SqAxioms
  SqAxioms-intro Q nat tp stable adem = record
    { Sq = Q ; natural = nat ; top = tp ; stab = stable ; A5 = adem }
