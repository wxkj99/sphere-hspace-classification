{-# OPTIONS --safe --cubical --lossy-unification #-}
module Hopf.StableRecognitionSmashHomotopyPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms using (GroupHom; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp.Properties using (·Susp≡·→Ω)
open import Cubical.Homotopy.Loopspace using (Ω^_; ·→Ω)
open import Cubical.Homotopy.Group.Base
  using (πGr; π'Gr; π'∘∙Hom; ∙Π)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionPointedMappingLoops as Mapping

-- A construction from a given actual smash map.  The first variable
-- uses loop representatives and the second uses sphere representatives;
-- the standard sphere/loop GroupIso will convert the latter afterward.
module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (n m : ℕ) where
  module M = Mapping.Smash X Y Z μ

  First Second Target : Group ℓ-zero
  First = πGr (suc n) X
  Second = π'Gr (suc m) Y
  Target = π'Gr (suc m) ((Ω^ (suc (suc n))) Z)

  module F = GroupStr (snd First)
  module S = GroupStr (snd Second)
  module T = GroupStr (snd Target)

  representative : typ ((Ω^ (suc (suc n))) X)
    → S₊∙ (suc (suc m)) →∙ Y
    → S₊∙ (suc (suc m)) →∙ (Ω^ (suc (suc n))) Z
  representative p g = fst (M.adjoint (suc (suc n))) p ∘∙ g

  product : fst First → fst Second → fst Target
  product = ST.rec2 ST.squash₂ (λ p g → ST.∣ representative p g ∣₂)

  opaque
    representative-add : (p q : typ ((Ω^ (suc (suc n))) X))
      (g : S₊∙ (suc (suc m)) →∙ Y)
      → representative (p ∙ q) g ≡ ∙Π (representative p g) (representative q g)
    representative-add p q g =
      cong (_∘∙ g) (M.adjoint-add (suc n) p q)
      ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) refl
      ∙ sym (·Susp≡·→Ω (S₊∙ (suc m)) (representative p g) (representative q g))

    left-add : (x x' : fst First) (y : fst Second)
      → product (F._·_ x x') y ≡ T._·_ (product x y) (product x' y)
    left-add = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit)
      (λ p q g → cong ST.∣_∣₂ (representative-add p q g))

    right-add : (x : fst First) (y y' : fst Second)
      → product x (S._·_ y y') ≡ T._·_ (product x y) (product x y')
    right-add = ST.elim3 (λ _ _ _ → ST.isSetPathImplicit)
      (λ p g h → IsGroupHom.pres·
        (snd (π'∘∙Hom (suc m) (fst (M.adjoint (suc (suc n))) p)))
        ST.∣ g ∣₂ ST.∣ h ∣₂)

  left : fst Second → GroupHom First Target
  fst (left y) x = product x y
  snd (left y) = makeIsGroupHom (λ x x' → left-add x x' y)

  right : fst First → GroupHom Second Target
  fst (right x) = product x
  snd (right x) = makeIsGroupHom (right-add x)

  product-representative : (p : typ ((Ω^ (suc (suc n))) X))
    (g : S₊∙ (suc (suc m)) →∙ Y)
    → product ST.∣ p ∣₂ ST.∣ g ∣₂ ≡ ST.∣ representative p g ∣₂
  product-representative p g = refl
