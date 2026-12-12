{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareHopfBase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Fin using (Fin; fzero; fone; fzero≠fone; isSetFin)
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Pushout
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_; 0ₕ-⌣)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Sphere.WhiteheadSquareAxioms using (H)
open import Sphere.WhiteheadSquareCohomology
open import Sphere.WhiteheadSquareThreeCell using (two-nonzero-equal; nonzero-Fin2)
open import Sphere.MooreAlgebra using (equiv-reflect-zero)

Map : Type₀
Map = S₊∙ 7 →∙ S₊∙ 4

C : Map → Type₀
C f = cofib (fst f)

opaque
  α-equiv : (f : Map) → AbGroupEquiv (coHomGr 4 ℤ/2 (C f)) ℤ/2
  α-equiv f = compGroupEquiv
    (Cofibre.restriction-equiv (fst f) 3 (sphere-below 2 3) (sphere-below 3 2))
    (Hⁿ[Sⁿ,G]≅G ℤ/2 3)

  sphere-top : AbGroupEquiv (coHomGr 7 ℤ/2 (S₊ 7)) ℤ/2
  sphere-top = Hⁿ[Sⁿ,G]≅G ℤ/2 6

  δ-inverse : (f : Map)
    → AbGroupEquiv (coHomGr 8 ℤ/2 (C f)) (coHomGr 7 ℤ/2 (S₊ 7))
  δ-inverse f = invGroupEquiv (Cofibre.δ-equiv (fst f) 6 (sphere-above 3 2) (sphere-above 3 3))

  β-equiv : (f : Map) → AbGroupEquiv (coHomGr 8 ℤ/2 (C f)) ℤ/2
  β-equiv f = compGroupEquiv (δ-inverse f) sphere-top

  δ-inverse-section : (f : Map) (x : H 8 (C f))
    → Cofibre.δ (fst f) 7 (fst (fst (δ-inverse f)) x) ≡ x
  δ-inverse-section f x =
    sym (Cofibre.δ-equiv-formula (fst f) 6 (sphere-above 3 2) (sphere-above 3 3)
      (fst (fst (δ-inverse f)) x))
    ∙ secEq (fst (Cofibre.δ-equiv (fst f) 6 (sphere-above 3 2) (sphere-above 3 3))) x

  β-factor : (f : Map) (x : H 8 (C f))
    → fst (fst (β-equiv f)) x ≡ fst (fst sphere-top) (fst (fst (δ-inverse f)) x)
  β-factor f x = refl

  α-equiv-formula : (f : Map) (x : H 4 (C f))
    → fst (fst (α-equiv f)) x ≡ fst (fst (Hⁿ[Sⁿ,G]≅G ℤ/2 3)) (coHomFun 4 inr x)
  α-equiv-formula f x = cong (fst (fst (Hⁿ[Sⁿ,G]≅G ℤ/2 3)))
    (Cofibre.restriction-equiv-formula (fst f) 3 (sphere-below 2 3) (sphere-below 3 2) x)

  β-δ : (f : Map) (x : H 7 (S₊ 7))
    → fst (fst (β-equiv f)) (Cofibre.δ (fst f) 7 x)
      ≡ fst (fst sphere-top) x
  β-δ f x = cong (fst (fst (β-equiv f)))
      (sym (Cofibre.δ-equiv-formula (fst f) 6 (sphere-above 3 2) (sphere-above 3 3) x))
    ∙ cong (fst (fst sphere-top))
      (retEq (fst (Cofibre.δ-equiv (fst f) 6 (sphere-above 3 2) (sphere-above 3 3))) x)

α : (f : Map) → H 4 (C f)
α f = invEq (fst (α-equiv f)) fone

square : (f : Map) → H 8 (C f)
square f = _⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} (α f) (α f)

h₂-raw : Map → Fin 2
h₂-raw f = fst (fst (β-equiv f)) (square f)

h₂ : π' 7 (S₊∙ 4) → Fin 2
h₂ = ST.rec isSetFin h₂-raw

opaque
  HopfClass : (f : Map) → H 7 (S₊ 7)
  HopfClass f = fst (fst (δ-inverse f)) (square f)

  HopfClass-section : (f : Map) → Cofibre.δ (fst f) 7 (HopfClass f) ≡ square f
  HopfClass-section f = δ-inverse-section f (square f)

  h₂-class-formula : (f : Map) → h₂-raw f ≡ fst (fst sphere-top) (HopfClass f)
  h₂-class-formula f = β-factor f (square f)

CupWitness : Map → Type₀
CupWitness f = Σ[ x ∈ H 4 (C f) ]
  (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = ℤ/2} → ⊥)

opaque
  α-coefficient : (f : Map)
    → fst (fst (Hⁿ[Sⁿ,G]≅G ℤ/2 3)) (coHomFun 4 inr (α f)) ≡ fone
  α-coefficient f = sym (α-equiv-formula f (α f)) ∙ secEq (fst (α-equiv f)) fone

  α-unique : (f : Map) (x : H 4 (C f))
    → fst (fst (Hⁿ[Sⁿ,G]≅G ℤ/2 3)) (coHomFun 4 inr x) ≡ fone → x ≡ α f
  α-unique f x p = sym (retEq (fst (α-equiv f)) x)
    ∙ cong (invEq (fst (α-equiv f))) (α-equiv-formula f x ∙ p)

  α-nonzero : (f : Map) → α f ≡ 0ₕ 4 {G = ℤ/2} → ⊥
  α-nonzero f p = fzero≠fone (sym
    (sym (secEq (fst (α-equiv f)) fone)
      ∙ cong (fst (fst (α-equiv f))) p ∙ IsGroupHom.pres1 (snd (α-equiv f))))

  witness→h₂-one : (f : Map) → CupWitness f → h₂-raw f ≡ fone
  witness→h₂-one f (x , nz) = nonzero-Fin2 (h₂-raw f) nonzero
    where
    x-nonzero : x ≡ 0ₕ 4 {G = ℤ/2} → ⊥
    x-nonzero p = nz
      (cong₂ (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4}) p p
        ∙ 0ₕ-⌣ {G'' = ℤ/2Ring} 4 4 (0ₕ 4 {G = ℤ/2}))
    x-is-α : x ≡ α f
    x-is-α = two-nonzero-equal (coHomGr 4 ℤ/2 (C f))
      (GroupEquiv→GroupHom (α-equiv f)) (equiv-reflect-zero (α-equiv f))
      x (α f) x-nonzero (α-nonzero f)
    nonzero : h₂-raw f ≡ fzero → ⊥
    nonzero p = nz
      (cong₂ (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4}) x-is-α x-is-α
        ∙ equiv-reflect-zero (β-equiv f) (square f) p)

  h₂-one→witness : (f : Map) → h₂-raw f ≡ fone → CupWitness f
  h₂-one→witness f one = α f , λ p → fzero≠fone
    (sym (IsGroupHom.pres1 (snd (β-equiv f)))
      ∙ sym (cong (fst (fst (β-equiv f))) p) ∙ one)
