{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareThreeCell where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.Data.Fin using (Fin; fzero; fone)
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Sphere.MooreAlgebra using (equiv-reflect-zero)
open import Sphere.MooreSqSuspension using (sphere-double)
open import Sphere.WhiteheadSquareAxioms
open import Sphere.WhiteheadSquareConsequences
open import Sphere.WhiteheadSquareMoore using (M; M∙; v)
open import Sphere.WhiteheadSquareCohomology
open import Sphere.WhiteheadSquareStability
open import Sphere.WhiteheadSquareSqOne

opaque
  pullback-compose : (n : ℕ) {A B C : Type₀} (f : A → B) (g : B → C) (x : H n C)
    → coHomFun n f (coHomFun n g x) ≡ coHomFun n (g ∘ f) x
  pullback-compose n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  nonzero-Fin2 : (x : Fin 2) → (x ≡ fzero → ⊥) → x ≡ fone
  nonzero-Fin2 = ℤ/2-elim (λ no → Empty.rec (no refl)) (λ _ → refl)

  two-nonzero-equal : (G : AbGroup ℓ-zero) (f : AbGroupHom G ℤ/2)
    → isInjective f → (x y : fst G)
    → (x ≡ AbGroupStr.0g (snd G) → ⊥) → (y ≡ AbGroupStr.0g (snd G) → ⊥) → x ≡ y
  two-nonzero-equal G f inject x y nx ny = isInjective→isMono f inject
    (nonzero-Fin2 (fst f x) (λ p → nx (inject x p))
      ∙ sym (nonzero-Fin2 (fst f y) (λ p → ny (inject y p))))

module Quotient {A : Pointed₀} {B : Type₀} (f : typ A → B) where
  module C = Cofibre f

  opaque
    quotient-reflects-zero : (n : ℕ) → Vanish (suc n) B
      → (x : H (suc (suc n)) (Susp (typ A)))
      → coHomFun (suc (suc n)) C.quotient x ≡ 0ₕ (suc (suc n))
      → x ≡ 0ₕ (suc (suc n))
    quotient-reflects-zero n zeroB x p = sym (secEq E x)
      ∙ cong (fst E) a-zero
      ∙ IsGroupHom.pres1 (snd (suspensionEquiv n A))
      where
      E : H (suc n) (typ A) ≃ H (suc (suc n)) (Susp (typ A))
      E = fst (suspensionEquiv n A)
      a : H (suc n) (typ A)
      a = invEq E x
      a-zero : a ≡ 0ₕ (suc n)
      a-zero = C.δ-injective n zeroB a
        (sym (C.quotient-suspension (suc n) a)
          ∙ cong (coHomFun (suc (suc n)) C.quotient)
            (sym (suspensionEquiv-formula n A a) ∙ secEq E x)
          ∙ p)

module ThreeCellOperations (ops : SqAxioms) (g : M∙ 8 →∙ S₊∙ 6) where
  open SqAxioms ops
  open Consequences ops
  open ThreeCell g
  open MooreSqOne ops

  y₁₀ : H 10 X
  y₁₀ = coHomFun 10 C.quotient yΣM

  opaque
    Sq¹-y₁₀-nonzero : Sq 10 1 (9 , refl) y₁₀ ≡ 0ₕ 11 {G = ℤ/2} → ⊥
    Sq¹-y₁₀-nonzero p = Sq¹-yΣM-nonzero
      (Quotient.quotient-reflects-zero {A = M∙ 8} (fst g) 9 (sphere-above 5 3)
        (Sq 10 1 (9 , refl) yΣM)
        (natural C.quotient 10 1 (9 , refl) yΣM ∙ p))

    y₁₀-nonzero : y₁₀ ≡ 0ₕ 10 {G = ℤ/2} → ⊥
    y₁₀-nonzero p = Sq¹-y₁₀-nonzero
      (cong (Sq 10 1 (9 , refl)) p ∙ Sq-zero 10 1 10 (9 , refl) refl)

  private
    down : AbGroupEquiv (coHomGr 10 ℤ/2 X) (coHomGr 9 ℤ/2 (M 8))
    down = invGroupEquiv H¹⁰-boundary
    sphere : AbGroupEquiv (coHomGr 9 ℤ/2 (S₊ 9)) ℤ/2
    sphere = Hⁿ[Sⁿ,G]≅G ℤ/2 8
    detect : AbGroupHom (coHomGr 10 ℤ/2 X) ℤ/2
    detect = compGroupHom (GroupEquiv→GroupHom down)
      (compGroupHom (coHomHom {G = ℤ/2} 9 inr) (GroupEquiv→GroupHom sphere))

  opaque
    detect-injective : isInjective detect
    detect-injective x p = equiv-reflect-zero down x
      (Cofibre.R.restriction-kernel-zero (fst (sphere-double 8)) 8 (sphere-below 7 0)
        (fst (fst down) x) (equiv-reflect-zero sphere _ p))

    nonzero-is-y₁₀ : (x : H 10 X) → (x ≡ 0ₕ 10 {G = ℤ/2} → ⊥) → x ≡ y₁₀
    nonzero-is-y₁₀ x nx = two-nonzero-equal (coHomGr 10 ℤ/2 X) detect detect-injective
      x y₁₀ nx y₁₀-nonzero

    no-nonzero-Sq⁴ : (x : H 6 X) → (Sq 6 4 (2 , refl) x ≡ 0ₕ 10 {G = ℤ/2} → ⊥) → ⊥
    no-nonzero-Sq⁴ x nz = three-cell-contradiction x y₁₀ H⁷-zero H⁹-zero
      (nonzero-is-y₁₀ (Sq 6 4 (2 , refl) x) nz) Sq¹-y₁₀-nonzero

module Subcomplex (f : S₊∙ 7 →∙ S₊∙ 4) (g : M∙ 8 →∙ S₊∙ 6)
  (restriction : fst g ∘ inr ≡ fst (v f)) where
  open ThreeCell g
  Cv = cofib (fst (v f))
  module V = Cofibre (fst (v f))

  inclusion : Cv → X
  inclusion (inl _) = inl tt
  inclusion (inr b) = inr b
  inclusion (push a j) = (push (inr a) ∙ cong inr (funExt⁻ restriction a)) j

  lift-class : H 6 Cv → H 6 X
  lift-class x = invEq (fst H⁶-restriction) (coHomFun 6 inr x)

  opaque
    lift-restriction : (x : H 6 Cv) → coHomFun 6 inclusion (lift-class x) ≡ x
    lift-restriction x = V.R.restriction-mono 5 (sphere-below 4 3) _ _
      (pullback-compose 6 inr inclusion (lift-class x)
        ∙ sym (H⁶-restriction-formula (lift-class x))
        ∙ secEq (fst H⁶-restriction) (coHomFun 6 inr x))

  module WithSquares (ops : SqAxioms) where
    open SqAxioms ops
    opaque
      nonzero-lifts : (x : H 6 Cv) → (Sq 6 4 (2 , refl) x ≡ 0ₕ 10 {G = ℤ/2} → ⊥)
        → Sq 6 4 (2 , refl) (lift-class x) ≡ 0ₕ 10 {G = ℤ/2} → ⊥
      nonzero-lifts x nz p = nz
        (sym (cong (Sq 6 4 (2 , refl)) (lift-restriction x))
          ∙ sym (natural inclusion 6 4 (2 , refl) (lift-class x))
          ∙ cong (coHomFun 10 inclusion) p
          ∙ IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} 10 inclusion)))
