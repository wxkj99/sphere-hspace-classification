{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqStable where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (coHomRedℤ)
open import Sphere.Steenrod.Base using (Sq; SqRed; Sq-nat; SqRed-forget)
open import Sphere.Steenrod.Properties using (σ; σIso; Sq-σ; Sq≡⌣)
open import Sphere.NatLemmas using (+'-suc')
open import Sphere.Moore using (M₄∙)
open import Sphere.MooreTwo using (twoM₄)
open import Sphere.MooreSqCofibre using (K; twoM₄-nonnull-from-Sq²)

private
  variable
    ℓ : Level

opaque
  σ-zero : (n : ℕ) (X : Pointed ℓ) → σ n X (0ₕ∙ n) ≡ 0ₕ∙ (suc n)
  σ-zero n X = IsGroupHom.pres1
    (snd (invGroupIso (coHomRedℤ.suspMapIso {G = ℤ/2} (pos n) {A = X})))

  σ-reflects-zero : (n : ℕ) (X : Pointed ℓ) (x : coHomRed n ℤ/2 X)
    → σ n X x ≡ 0ₕ∙ (suc n) → x ≡ 0ₕ∙ n
  σ-reflects-zero n X x p = sym (Iso.ret (σIso n X) x)
    ∙ cong (Iso.inv (σIso n X)) (p ∙ sym (σ-zero n X))
    ∙ Iso.ret (σIso n X) (0ₕ∙ n)

  -- The degree paths in Sq-σ are propositionally, not judgmentally, refl.
  erase-degree-loop : (X : Pointed ℓ) (n : ℕ) (p : n ≡ n)
    (x : coHomRed n ℤ/2 X)
    → subst (λ k → coHomRed k ℤ/2 X) p x ≡ x
  erase-degree-loop X n p x =
    cong (λ q → subst (λ k → coHomRed k ℤ/2 X) q x) (isSetℕ n n p refl)
    ∙ transportRefl x

  Sq²-σ₂ : (X : Pointed ℓ) (x : coHomRed 2 ℤ/2 X)
    → SqRed {n = 3} 2 (σ 2 X x) ≡ σ 4 X (SqRed {n = 2} 2 x)
  Sq²-σ₂ X x = Sq-σ 2 2 X x
    ∙ erase-degree-loop (Susp∙ (typ X)) 5 (+'-suc' 2 2)
        (σ 4 X (SqRed {n = 2} 2 x))

  Sq²-σ₃ : (X : Pointed ℓ) (x : coHomRed 3 ℤ/2 X)
    → SqRed {n = 4} 2 (σ 3 X x) ≡ σ 5 X (SqRed {n = 3} 2 x)
  Sq²-σ₃ X x = Sq-σ 3 2 X x
    ∙ erase-degree-loop (Susp∙ (typ X)) 6 (+'-suc' 2 3)
        (σ 5 X (SqRed {n = 3} 2 x))

σ² : (X : Pointed ℓ) → coHomRed 2 ℤ/2 X
  → coHomRed 4 ℤ/2 (Susp∙ (Susp (typ X)))
σ² X x = σ 3 (Susp∙ (typ X)) (σ 2 X x)

opaque
  Sq²-σ²-nonzero : (X : Pointed ℓ) (x : coHomRed 2 ℤ/2 X)
    → (SqRed {n = 2} 2 x ≡ 0ₕ∙ 4 → ⊥)
    → SqRed {n = 4} 2 (σ² X x) ≡ 0ₕ∙ 6 → ⊥
  Sq²-σ²-nonzero X x nonzero p = nonzero
    (σ-reflects-zero 4 X (SqRed {n = 2} 2 x)
      (σ-reflects-zero 5 (Susp∙ (typ X)) (σ 4 X (SqRed {n = 2} 2 x))
        (sym (cong (σ 5 (Susp∙ (typ X))) (Sq²-σ₂ X x))
         ∙ sym (Sq²-σ₃ (Susp∙ (typ X)) (σ 2 X x)) ∙ p)))

  forget-reduced-injective : (n : ℕ) (X : Pointed ℓ)
    (x y : coHomRed (suc n) ℤ/2 X)
    → ST.map fst x ≡ ST.map fst y → x ≡ y
  forget-reduced-injective n X x y p = sym (secEq E x)
    ∙ cong (fst E) p ∙ secEq E y
    where
    E : coHom (suc n) ℤ/2 (typ X) ≃ coHomRed (suc n) ℤ/2 X
    E = fst (coHom≅coHomRed n ℤ/2 X)

  forget-Sq²-nonzero : (X : Pointed ℓ) (x : coHomRed 4 ℤ/2 X)
    → (SqRed {n = 4} 2 x ≡ 0ₕ∙ 6 → ⊥)
    → Sq {n = 4} 2 (ST.map fst x) ≡ 0ₕ 6 → ⊥
  forget-Sq²-nonzero X x nonzero p = nonzero
    (forget-reduced-injective 5 X (SqRed {n = 4} 2 x) (0ₕ∙ 6)
      (SqRed-forget {n = 4} 2 x ∙ p))

  cup-square-detects-Sq² : (X : Pointed ℓ) (z : coHomRed 2 ℤ/2 X)
    → (_⌣_ {G'' = ℤ/2Ring} {n = 2} {m = 2}
         (ST.map fst z) (ST.map fst z) ≡ 0ₕ 4 → ⊥)
    → SqRed {n = 2} 2 z ≡ 0ₕ∙ 4 → ⊥
  cup-square-detects-Sq² X z nonzero p = nonzero
    (sym (Sq≡⌣ 2 (ST.map fst z)) ∙ sym (SqRed-forget {n = 2} 2 z)
     ∙ cong (ST.map fst) p)

  Sq²-equiv-nonzero : {A B : Type ℓ} (e : A ≃ B) (x : coHom 4 ℤ/2 B)
    → (Sq {n = 4} 2 x ≡ 0ₕ 6 → ⊥)
    → Sq {n = 4} 2 (coHomFun 4 (fst e) x) ≡ 0ₕ 6 → ⊥
  Sq²-equiv-nonzero {A = A} {B = B} e x nonzero p = nonzero
    (sym (retEq E (Sq {n = 4} 2 x))
     ∙ cong (invEq E) (Sq-nat (fst e) {n = 4} 2 x ∙ p
       ∙ sym (IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} 6 (fst e)))))
     ∙ retEq E (0ₕ 6))
    where
    E : coHom 6 ℤ/2 B ≃ coHom 6 ℤ/2 A
    E = fst (coHomEquiv {G = ℤ/2} 6 (equivToIso e))

  -- All stability and naturality needed for the final contradiction.
  -- The two explicit inputs below are the geometric and product parts
  -- of step (2); this theorem does not assert either input unconditionally.
  twoM₄-nonnull-from-double-suspension-square : (X : Pointed₀)
    → K ≃ Susp (Susp (typ X))
    → (z : coHomRed 2 ℤ/2 X)
    → (_⌣_ {G'' = ℤ/2Ring} {n = 2} {m = 2}
         (ST.map fst z) (ST.map fst z) ≡ 0ₕ 4 → ⊥)
    → PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁ → ⊥
  twoM₄-nonnull-from-double-suspension-square X e z nonzero =
    twoM₄-nonnull-from-Sq² (coHomFun 4 (fst e) (ST.map fst (σ² X z)))
      (Sq²-equiv-nonzero e (ST.map fst (σ² X z))
        (forget-Sq²-nonzero (Susp∙ (Susp (typ X))) (σ² X z)
          (Sq²-σ²-nonzero X z (cup-square-detects-Sq² X z nonzero))))
