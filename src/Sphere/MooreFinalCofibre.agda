{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreFinalCofibre where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Sigma
open import Cubical.HITs.Pushout.Base
open import Cubical.HITs.SmashProduct.Base
open import Sphere.MooreFinalCofibreUP public
open import Sphere.MooreFinalCofibreAdj public
open import Sphere.MooreSqGeometryBase using (cofibre-smash-comparison∙)
open import Sphere.MooreFinalCofibreCanonical public using (cofibre-smash-maps-isEquiv)

private
  reverse-path-Iso : {T : Type₀} {a b : T} → Iso (a ≡ b) (b ≡ a)
  Iso.fun reverse-path-Iso = sym
  Iso.inv reverse-path-Iso = sym
  Iso.sec reverse-path-Iso _ = refl
  Iso.ret reverse-path-Iso _ = refl

opaque
  cofibre-maps-fibre-Iso : {A B : Pointed₀}
    (f : A →∙ B) (Y : Pointed₀)
    → Iso (cofib∙ (fst f) →∙ Y)
        (fiber (λ (g : B →∙ Y) → g ∘∙ f) (const∙ A Y))
  cofibre-maps-fibre-Iso f Y = compIso (cofibre-maps-Iso f Y)
    (Σ-cong-iso-snd (λ g → reverse-path-Iso))

  -- Paper step (i): identify the fibre of restriction under SmashAdjIso,
  -- then apply the pointed cofibre UP a second time.
  -- This generic mapping-space Iso needs no homogeneity assumption.
  -- For homogeneous targets the separately proved theorem re-exported above
  -- identifies actual canonical precomposition as an equivalence.
  cofibre-smash-maps-Iso : {A B : Pointed₀} (f : A →∙ B)
    (X Y : Pointed₀)
    → Iso ((cofib∙ (fst f) ⋀∙ X) →∙ Y)
           (cofib∙ (f ⋀→ idfun∙ X) →∙ Y)
  cofibre-smash-maps-Iso {A} {B} f X Y = invIso
    (compIso (cofibre-maps-fibre-Iso (f ⋀→∙ idfun∙ X) Y)
      (compIso
        (fibre-square-Iso
          (SmashAdjIso {A = B} {B = X} {C = Y})
          (SmashAdjIso {A = A} {B = X} {C = Y})
          (λ g → g ∘∙ (f ⋀→∙ idfun∙ X))
          (λ g → g ∘∙ f)
          (smash-curry-precompose-generic f)
          (const∙ (A ⋀∙ X) Y) (const∙ A (X →∙ Y ∙))
          (smash-curry-constant-generic A X Y))
        (compIso (invIso (cofibre-maps-fibre-Iso f (X →∙ Y ∙)))
          (invIso SmashAdjIso))))

-- The final API uses the existing comparison itself, so naturality and
-- preservation of the constant map are ordinary pointed-composition laws.
cofibre-smash-precompose : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
  → ((cofib∙ (fst f) ⋀∙ X) →∙ Y) → cofib∙ (f ⋀→ idfun∙ X) →∙ Y
cofibre-smash-precompose f X Y g = g ∘∙ cofibre-smash-comparison∙ f X

opaque
  cofibre-smash-precompose-natural : {A B Y Z : Pointed₀}
    (f : A →∙ B) (X : Pointed₀) (h : Y →∙ Z)
    (g : (cofib∙ (fst f) ⋀∙ X) →∙ Y)
    → cofibre-smash-precompose f X Z (h ∘∙ g)
      ≡ h ∘∙ cofibre-smash-precompose f X Y g
  cofibre-smash-precompose-natural f X h g =
    ∘∙-assoc h g (cofibre-smash-comparison∙ f X)

  cofibre-smash-precompose-constant : {A B : Pointed₀}
    (f : A →∙ B) (X Y : Pointed₀)
    → cofibre-smash-precompose f X Y (const∙ (cofib∙ (fst f) ⋀∙ X) Y)
      ≡ const∙ (cofib∙ (f ⋀→ idfun∙ X)) Y
  cofibre-smash-precompose-constant f X Y = ΣPathP (refl , sym (rUnit refl))

cofibre-smash-canonical-Iso : {A B : Pointed₀} (f : A →∙ B) (X Y : Pointed₀)
  → isHomogeneous Y
  → Iso ((cofib∙ (fst f) ⋀∙ X) →∙ Y) (cofib∙ (f ⋀→ idfun∙ X) →∙ Y)
cofibre-smash-canonical-Iso f X Y hom = equivToIso
  (cofibre-smash-precompose f X Y , cofibre-smash-maps-isEquiv f X Y hom)
