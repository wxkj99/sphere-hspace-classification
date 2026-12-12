{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareStability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Int using (pos)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.EilenbergSteenrod using (coHomRedℤ)
open import Sphere.NatLemmas using (+'-suc')
open import Sphere.WhiteheadSquareAxioms

open PlusBis

one≤ : (n : ℕ) → 1 ≤ suc n
one≤ n = n , +-comm n 1

suspensionEquiv : (n : ℕ) (Z : Pointed₀)
  → AbGroupEquiv (coHomGr (suc n) ℤ/2 (typ Z))
      (coHomGr (suc (suc n)) ℤ/2 (Susp (typ Z)))
suspensionEquiv n Z = compGroupEquiv (coHom≅coHomRed n ℤ/2 Z)
  (compGroupEquiv
    (GroupIso→GroupEquiv (invGroupIso (coHomRedℤ.suspMapIso {G = ℤ/2} (pos (suc n)) {A = Z})))
    (invGroupEquiv (coHom≅coHomRed (suc n) ℤ/2 (Susp∙ (typ Z)))))

opaque
  suspensionEquiv-formula : (n : ℕ) (Z : Pointed₀) (x : H (suc n) (typ Z))
    → fst (fst (suspensionEquiv n Z)) x ≡ suspend-class (suc n) x
  suspensionEquiv-formula n Z x =
    cong (ST.map fst) (sym (σ-formula (suc n) Z (fst (fst (coHom≅coHomRed n ℤ/2 Z)) x)))
    ∙ sym (suspend-forget (suc n) Z (fst (fst (coHom≅coHomRed n ℤ/2 Z)) x))
    ∙ cong (suspend-class (suc n)) (retEq (fst (coHom≅coHomRed n ℤ/2 Z)) x)

  suspend-zero : (n : ℕ) (Z : Pointed₀)
    → suspend-class (suc n) (0ₕ (suc n) {G = ℤ/2} {A = typ Z}) ≡ 0ₕ (suc (suc n))
  suspend-zero n Z = sym (suspensionEquiv-formula n Z (0ₕ (suc n)))
    ∙ IsGroupHom.pres1 (snd (suspensionEquiv n Z))

  suspend-reflects-zero : (n : ℕ) (Z : Pointed₀) (x : H (suc n) (typ Z))
    → suspend-class (suc n) x ≡ 0ₕ (suc (suc n)) → x ≡ 0ₕ (suc n)
  suspend-reflects-zero n Z x p = sym (retEq E x)
    ∙ cong (invEq E) (suspensionEquiv-formula n Z x ∙ p
      ∙ sym (IsGroupHom.pres1 (snd (suspensionEquiv n Z))))
    ∙ retEq E (0ₕ (suc n))
    where
    E : H (suc n) (typ Z) ≃ H (suc (suc n)) (Susp (typ Z))
    E = fst (suspensionEquiv n Z)

  erase-degree-loop : (n : ℕ) (Z : Type₀) (p : n ≡ n) (x : H n Z)
    → subst (λ k → H k Z) p x ≡ x
  erase-degree-loop n Z p x =
    cong (λ q → subst (λ k → H k Z) q x) (isSetℕ n n p refl) ∙ transportRefl x

  subst-zero : {n m : ℕ} (Z : Type₀) (p : n ≡ m)
    → subst (λ k → H k Z) p (0ₕ n) ≡ 0ₕ m
  subst-zero {n} Z = J (λ m p → subst (λ k → H k Z) p (0ₕ n) ≡ 0ₕ m)
    (transportRefl (0ₕ n))

module Stable (ops : SqAxioms) where
  open SqAxioms ops
  open Laws ops

  opaque
    -- Positive unreduced cohomology is identified with reduced
    -- cohomology by the library's canonical equivalence.
    stable : (n i : ℕ) (p : i ≤ suc n) (Z : Pointed₀) (x : H (suc n) (typ Z))
      → Sq (suc (suc n)) i (≤-trans p (≤-suc ≤-refl)) (suspend-class (suc n) x)
        ≡ subst (λ k → H k (Susp (typ Z))) (+'-suc' i (suc n))
          (suspend-class (i +' suc n) (Sq (suc n) i p x))
    stable n i p Z x =
      cong (Sq (suc (suc n)) i (≤-trans p (≤-suc ≤-refl)))
        (cong (suspend-class (suc n)) (sym (retEq E x))
          ∙ suspend-forget (suc n) Z (fst E x))
      ∙ stab-at (suc n) i p Z (fst E x)
      ∙ cong (λ t → subst (λ k → H k (Susp (typ Z))) (+'-suc' i (suc n))
          (suspend-class (i +' suc n) (Sq (suc n) i p t))) (retEq E x)
      where
      E : H (suc n) (typ Z) ≃ coHomRed (suc n) ℤ/2 Z
      E = fst (coHom≅coHomRed n ℤ/2 Z)

    Sq-proof : {Z : Type₀} (n i : ℕ) (p q : i ≤ n) (x : H n Z)
      → Sq n i p x ≡ Sq n i q x
    Sq-proof n i p q x = cong (λ r → Sq n i r x) (isProp≤ p q)

    Sq¹-suspension : (n : ℕ) (Z : Pointed₀) (x : H (suc n) (typ Z))
      → Sq (suc (suc n)) 1 (one≤ (suc n)) (suspend-class (suc n) x)
        ≡ suspend-class (suc (suc n)) (Sq (suc n) 1 (one≤ n) x)
    Sq¹-suspension n Z x =
      Sq-proof (suc (suc n)) 1 (one≤ (suc n)) (≤-trans (one≤ n) (≤-suc ≤-refl)) _
      ∙ stable n 1 (one≤ n) Z x
      ∙ erase-degree-loop (suc (suc (suc n))) (Susp (typ Z)) (+'-suc' 1 (suc n)) _

    Sq¹-suspension-nonzero : (n : ℕ) (Z : Pointed₀) (x : H (suc n) (typ Z))
      → (Sq (suc n) 1 (one≤ n) x ≡ 0ₕ (suc (suc n)) → ⊥)
      → Sq (suc (suc n)) 1 (one≤ (suc n)) (suspend-class (suc n) x)
          ≡ 0ₕ (suc (suc (suc n))) → ⊥
    Sq¹-suspension-nonzero n Z x nonzero p = nonzero
      (suspend-reflects-zero (suc n) Z (Sq (suc n) 1 (one≤ n) x)
        (sym (Sq¹-suspension n Z x) ∙ p))

    equiv-nonzero : (n i k : ℕ) (p : i ≤ n) (degree : i +' n ≡ k)
      {A B : Type₀} (e : A ≃ B) (x : H n B)
      → (Sq n i p x ≡ 0ₕ (i +' n) → ⊥)
      → Sq n i p (coHomFun n (fst e) x) ≡ 0ₕ (i +' n) → ⊥
    equiv-nonzero n i k p degree {A = A} {B = B} e x nonzero zero-path = nonzero
      (sym (retEq E (Sq n i p x))
        ∙ cong (invEq E) (natural (fst e) n i p x ∙ zero-path
          ∙ sym (IsGroupHom.pres1 (snd (coHomHom (i +' n) (fst e)))))
        ∙ retEq E (0ₕ (i +' n)))
      where
      E : H (i +' n) B ≃ H (i +' n) A
      E = fst (coHomEquiv {G = ℤ/2} (i +' n) (equivToIso e))
