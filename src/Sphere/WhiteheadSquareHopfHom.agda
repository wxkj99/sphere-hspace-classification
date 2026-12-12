{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareHopfHom where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin using (Fin; fone; isSetFin)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.Pushout
open import Cubical.HITs.Wedge
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.HopfInvariant.Homomorphism using (θ)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.Groups.Wedge
open import Sphere.WhiteheadSquareAxioms using (H)
open import Sphere.WhiteheadSquareCohomology
open import Sphere.WhiteheadSquareThreeCell using (pullback-compose)
open import Sphere.WhiteheadSquareCofibreNaturality
open import Sphere.WhiteheadSquarePinch
open import Sphere.WhiteheadSquareHopfBase

W : Type₀
W = S₊∙ 7 ⋁ S₊∙ 7

opaque
  wedge-vanish : (n : ℕ) → Vanish (suc n) (S₊ 7) → Vanish (suc n) W
  wedge-vanish n vanish x = sym (retEq (fst E) x)
    ∙ cong (invEq (fst E)) (ΣPathP (vanish (fst (fst (fst E) x)) , vanish (snd (fst (fst E) x))))
    ∙ IsGroupHom.pres1 (snd (invGroupEquiv E))
    where
    E : AbGroupEquiv (coHomGr (suc n) ℤ/2 W)
      (dirProdAb (coHomGr (suc n) ℤ/2 (S₊ 7)) (coHomGr (suc n) ℤ/2 (S₊ 7)))
    E = Hⁿ-⋁≅Hⁿ×Hⁿ {A = S₊∙ 7} {B = S₊∙ 7} ℤ/2 n

module Addition (f g : Map) where
  F : W → S₊ 4
  F = f ∨→ g
  C* : Type₀
  C* = cofib F
  module P = Cofibre F
  module Left = CofibreMap (fst f) F inl (idfun (S₊ 4)) refl
  module Right = CofibreMap (fst g) F inr (idfun (S₊ 4)) refl
  module Sum = CofibreMap (fst (∙Π f g)) F (θ {A = S₊∙ 6}) (idfun (S₊ 4))
    (funExt (pinch-decomposes 4 f g))

  sphere₄ : AbGroupEquiv (coHomGr 4 ℤ/2 (S₊ 4)) ℤ/2
  sphere₄ = Hⁿ[Sⁿ,G]≅G ℤ/2 3
  opaque
    α*-equiv : AbGroupEquiv (coHomGr 4 ℤ/2 C*) ℤ/2
    α*-equiv = compGroupEquiv
      (P.restriction-equiv 3 (wedge-vanish 2 (sphere-below 2 3)) (wedge-vanish 3 (sphere-below 3 2))) sphere₄

    α*-equiv-formula : (x : H 4 C*)
      → fst (fst α*-equiv) x ≡ fst (fst sphere₄) (coHomFun {G = ℤ/2} 4 inr x)
    α*-equiv-formula x = cong (fst (fst sphere₄))
      (P.restriction-equiv-formula 3
        (wedge-vanish 2 (sphere-below 2 3)) (wedge-vanish 3 (sphere-below 3 2)) x)

  α* : H 4 C*
  α* = invEq (fst α*-equiv) fone
  square* : H 8 C*
  square* = _⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} α* α*

  δ*-equiv : AbGroupEquiv (coHomGr 7 ℤ/2 W) (coHomGr 8 ℤ/2 C*)
  δ*-equiv = P.δ-equiv 6 (sphere-above 3 2) (sphere-above 3 3)
  a : H 7 W
  a = invEq (fst δ*-equiv) square*

  opaque
    α*-coefficient : fst (fst sphere₄) (coHomFun {G = ℤ/2} 4 inr α*) ≡ fone
    α*-coefficient = sym (α*-equiv-formula α*) ∙ secEq (fst α*-equiv) fone

    left-α : coHomFun {G = ℤ/2} 4 Left.map α* ≡ α f
    left-α = α-unique f (coHomFun {G = ℤ/2} 4 Left.map α*)
      (cong (fst (fst sphere₄)) (pullback-compose 4 inr Left.map α*) ∙ α*-coefficient)

    right-α : coHomFun {G = ℤ/2} 4 Right.map α* ≡ α g
    right-α = α-unique g (coHomFun {G = ℤ/2} 4 Right.map α*)
      (cong (fst (fst sphere₄)) (pullback-compose 4 inr Right.map α*) ∙ α*-coefficient)

    sum-α : coHomFun {G = ℤ/2} 4 Sum.map α* ≡ α (∙Π f g)
    sum-α = α-unique (∙Π f g) (coHomFun {G = ℤ/2} 4 Sum.map α*)
      (cong (fst (fst sphere₄)) (pullback-compose 4 inr Sum.map α*) ∙ α*-coefficient)

    mapped-square : (h : Map) (j : C h → C*) → coHomFun {G = ℤ/2} 4 j α* ≡ α h
      → coHomFun {G = ℤ/2} 8 j square* ≡ square h
    mapped-square h j bottom = cup-natural 4 4 j α* α*
      ∙ cong₂ (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4}) bottom bottom

    a-boundary : P.δ 7 a ≡ square*
    a-boundary = sym (P.δ-equiv-formula 6 (sphere-above 3 2) (sphere-above 3 3) a)
      ∙ secEq (fst δ*-equiv) square*

    -- Chase the boundary preimages as cohomology classes.  Apply the
    -- recursive sphere coefficient isomorphism only after this equality.
    class-along : (h : Map) (j : C h → C*) (u : S₊ 7 → W)
      → ((x : H 7 W) → coHomFun {G = ℤ/2} 8 j (P.δ 7 x)
          ≡ Cofibre.δ (fst h) 7 (coHomFun {G = ℤ/2} 7 u x))
      → coHomFun {G = ℤ/2} 8 j square* ≡ square h
      → HopfClass h ≡ coHomFun {G = ℤ/2} 7 u a
    class-along h j u natural square-map = isInjective→isMono
      (Cofibre.V.d (fst h) 7) (Cofibre.δ-injective (fst h) 6 (sphere-above 3 2))
      (HopfClass-section h ∙ sym square-map
        ∙ cong (coHomFun {G = ℤ/2} 8 j) (sym a-boundary) ∙ natural a)

    left-class : HopfClass f ≡ coHomFun {G = ℤ/2} 7 inl a
    left-class = class-along f Left.map inl (Left.boundary-natural 7)
      (mapped-square f Left.map left-α)

    right-class : HopfClass g ≡ coHomFun {G = ℤ/2} 7 inr a
    right-class = class-along g Right.map inr (Right.boundary-natural 7)
      (mapped-square g Right.map right-α)

    sum-class : HopfClass (∙Π f g) ≡ coHomFun {G = ℤ/2} 7 (θ {A = S₊∙ 6}) a
    sum-class = class-along (∙Π f g) Sum.map (θ {A = S₊∙ 6}) (Sum.boundary-natural 7)
      (mapped-square (∙Π f g) Sum.map sum-α)

    class-add : HopfClass (∙Π f g)
      ≡ _+ₕ_ {n = 7} {G = ℤ/2} (HopfClass f) (HopfClass g)
    class-add = sum-class ∙ pinch-cohomology 4 6 a
      ∙ cong₂ (_+ₕ_ {n = 7} {G = ℤ/2}) (sym left-class) (sym right-class)

    add : h₂-raw (∙Π f g) ≡ AbGroupStr._+_ (snd ℤ/2) (h₂-raw f) (h₂-raw g)
    add = h₂-class-formula (∙Π f g)
      ∙ cong (fst (fst sphere-top)) class-add
      ∙ IsGroupHom.pres· (snd sphere-top) (HopfClass f) (HopfClass g)
      ∙ cong₂ (AbGroupStr._+_ (snd ℤ/2)) (sym (h₂-class-formula f)) (sym (h₂-class-formula g))

opaque
  h₂-hom : GroupHom (π'Gr 6 (S₊∙ 4)) (AbGroup→Group ℤ/2)
  fst h₂-hom = h₂
  snd h₂-hom = makeIsGroupHom
    (ST.elim2 (λ _ _ → isProp→isSet (isSetFin _ _)) Addition.add)

  h₂-hom-formula : (x : π' 7 (S₊∙ 4)) → fst h₂-hom x ≡ h₂ x
  h₂-hom-formula x = refl
