{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareConsequences where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Unit
open import Cubical.Data.Empty using (⊥)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Sphere.WhiteheadSquareAxioms

open PlusBis

opaque
  sum3-first-zero : {Z : Type₀} (n : ℕ) (a b c : H n Z)
    → b ≡ 0ₕ n → c ≡ 0ₕ n → (a +ₕ b) +ₕ c ≡ 0ₕ n → a ≡ 0ₕ n
  sum3-first-zero n a b c bz cz total = sym
    (cong₂ (_+ₕ_ {n = n} {G = ℤ/2})
      (cong (_+ₕ_ {n = n} {G = ℤ/2} a) bz ∙ rUnitₕ n a) cz ∙ rUnitₕ n a)
    ∙ total

module Consequences (ops : SqAxioms) where
  open SqAxioms ops
  open Laws ops

  opaque
    Sq-zero : {Z : Type₀} (n i k : ℕ) (p : i ≤ n)
      → i +' n ≡ suc k → Sq {Z = Z} n i p (0ₕ n) ≡ 0ₕ (i +' n)
    Sq-zero {Z = Z} n i k p degree =
      cong (Sq {Z = Z} n i p)
        (sym (IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} n to-point))))
      ∙ sym (natural to-point n i p (0ₕ n))
      ∙ cong (coHomFun {G = ℤ/2} (i +' n) to-point) unit-zero
      ∙ IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} (i +' n) to-point))
      where
      to-point : Z → Unit
      to-point _ = tt
      unit-zero : Sq {Z = Unit} n i p (0ₕ n) ≡ 0ₕ (i +' n)
      unit-zero = subst (λ d → (y : H d Unit) → y ≡ 0ₕ d)
        (sym degree)
        (λ y → sym (snd (isContr-Hⁿ⁺¹[Unit,G] {G = ℤ/2} k) y))
        (Sq {Z = Unit} n i p (0ₕ n))

    A5-vanishing : {Z : Type₀} (x : H 6 Z)
      → ((y : H 7 Z) → y ≡ 0ₕ 7 {G = ℤ/2})
      → ((y : H 9 Z) → y ≡ 0ₕ 9 {G = ℤ/2})
      → Sq {Z = Z} 10 1 (9 , refl) (Sq {Z = Z} 6 4 (2 , refl) x) ≡ 0ₕ 11 {G = ℤ/2}
    A5-vanishing {Z = Z} x H7 H9 = sum3-first-zero 11
      (Sq {Z = Z} 10 1 (9 , refl) (Sq {Z = Z} 6 4 (2 , refl) x))
      (Sq {Z = Z} 9 2 (7 , refl) (Sq {Z = Z} 6 3 (3 , refl) x))
      (Sq {Z = Z} 7 4 (3 , refl) (Sq {Z = Z} 6 1 (5 , refl) x))
      (cong (Sq {Z = Z} 9 2 (7 , refl)) (H9 (Sq {Z = Z} 6 3 (3 , refl) x))
        ∙ Sq-zero 9 2 10 (7 , refl) refl)
      (cong (Sq {Z = Z} 7 4 (3 , refl)) (H7 (Sq {Z = Z} 6 1 (5 , refl) x))
        ∙ Sq-zero 7 4 10 (3 , refl) refl)
      (A5-at x)

    three-cell-contradiction : {Z : Type₀} (x : H 6 Z) (y : H 10 Z)
      → ((t : H 7 Z) → t ≡ 0ₕ 7 {G = ℤ/2})
      → ((t : H 9 Z) → t ≡ 0ₕ 9 {G = ℤ/2})
      → Sq {Z = Z} 6 4 (2 , refl) x ≡ y
      → (Sq {Z = Z} 10 1 (9 , refl) y ≡ 0ₕ 11 {G = ℤ/2} → ⊥)
      → ⊥
    three-cell-contradiction {Z = Z} x y H7 H9 square nonzero = nonzero
      (sym (cong (Sq {Z = Z} 10 1 (9 , refl)) square) ∙ A5-vanishing x H7 H9)
