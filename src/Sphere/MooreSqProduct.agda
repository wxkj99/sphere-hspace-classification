{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Fin using (fone; fzero≠fone)
open import Cubical.HITs.RPn using (RP²; point)
open import Cubical.HITs.SmashProduct
open import Cubical.HITs.Susp using (Susp)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
  using (_⌣ₖ_; ⌣ₖ-0ₖ; 0ₖ-⌣ₖ; assoc⌣ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (⌣ₖ-commℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RP2
  using (H²[RP²,ℤ/2]≅ℤ/2; ℤ/2→H²[RP²,ℤ/2]; ℤ/2→H²[RP²,ℤ/2]→ℤ/2)
open import Cubical.Cohomology.EilenbergMacLane.Rings.RP2wedgeS1
  using (gen-H¹RP²-raw)
open import Cubical.Cohomology.EilenbergMacLane.Rings.RP2 using (α²≡γ)
open import Sphere.Steenrod.Base using (Sq)
open import Sphere.Steenrod.Properties using (Sq≡⌣)
open import Sphere.Moore using (M₄∙)
open import Sphere.MooreTwo using (twoM₄)
open import Sphere.MooreSqCofibre using (K)
open import Sphere.MooreSqStable using (twoM₄-nonnull-from-double-suspension-square)

open import Sphere.MooreSqProductInterchange public

RP²∙ : Pointed₀
RP²∙ = RP² , point

a∙ : RP²∙ →∙ EM∙ ℤ/2 1
a∙ = gen-H¹RP²-raw , refl

a : coHom 1 ℤ/2 RP²
a = ST.∣ fst a∙ ∣₂

a²∙ : RP²∙ →∙ EM∙ ℤ/2 2
a²∙ = (λ x → cup 1 1 (fst a∙ x) (fst a∙ x)) , ⌣ₖ-0ₖ 1 1 (0ₖ 1)

opaque
  a²-generator : _⌣_ {G'' = ℤ/2Ring} {n = 1} {m = 1} a a
                ≡ ℤ/2→H²[RP²,ℤ/2] fone
  a²-generator = α²≡γ

  a²-nonzero : _⌣_ {G'' = ℤ/2Ring} {n = 1} {m = 1} a a ≡ 0ₕ 2 → ⊥
  a²-nonzero p = fzero≠fone (sym
    (sym (ℤ/2→H²[RP²,ℤ/2]→ℤ/2 fone)
     ∙ cong (fst (fst H²[RP²,ℤ/2]≅ℤ/2)) (sym a²-generator ∙ p)
     ∙ IsGroupHom.pres1 (snd H²[RP²,ℤ/2]≅ℤ/2)))

RP²-smash : Pointed₀
RP²-smash = RP²∙ ⋀∙ RP²∙

z∙ : RP²-smash →∙ EM∙ ℤ/2 2
z∙ = external∙ 1 1 a∙ a∙

z : coHomRed 2 ℤ/2 RP²-smash
z = ST.∣ z∙ ∣₂

top-product∙ : RP²-smash →∙ EM∙ ℤ/2 4
top-product∙ = external∙ 2 2 a²∙ a²∙

top-product : coHom 4 ℤ/2 (typ RP²-smash)
top-product = ST.∣ fst top-product∙ ∣₂

opaque
  z-square-is-top-product : _⌣_ {G'' = ℤ/2Ring} {n = 2} {m = 2}
      (ST.map fst z) (ST.map fst z) ≡ top-product
  z-square-is-top-product = cong ST.∣_∣₂ (cong fst pointed-square)
    where
    square∙ : RP²-smash →∙ EM∙ ℤ/2 4
    square∙ = (λ x → cup 2 2 (fst z∙ x) (fst z∙ x)) , ⌣ₖ-0ₖ 2 2 (0ₖ 2)
    pointed-square : square∙ ≡ top-product∙
    pointed-square = ⋀→∙Homogeneous≡ (isHomogeneousEM 4)
      (λ x y → cup-square-interchange (fst a∙ x) (fst a∙ y))

  Sq²-z-is-top-product : Sq {n = 2} 2 (ST.map fst z) ≡ top-product
  Sq²-z-is-top-product = Sq≡⌣ 2 (ST.map fst z) ∙ z-square-is-top-product

  -- Precisely the two outstanding inputs for this choice of smash model.
  -- In particular a²-nonzero alone does not prove top-product nonzero.
  twoM₄-nonnull-from-RP²-smash : K ≃ Susp (Susp (typ RP²-smash))
    → (top-product ≡ 0ₕ 4 → ⊥)
    → PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁ → ⊥
  twoM₄-nonnull-from-RP²-smash e top-nonzero =
    twoM₄-nonnull-from-double-suspension-square RP²-smash e z
      (λ p → top-nonzero (sym z-square-is-top-product ∙ p))
