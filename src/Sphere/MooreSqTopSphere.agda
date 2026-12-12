{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqTopSphere where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as Empty using (⊥)
open import Cubical.Data.Fin using (fzero; fone)
open import Cubical.HITs.S2 using (S²; S²∙)
open import Cubical.HITs.Sn using (S₊)
open import Cubical.HITs.Susp using (S²IsoSuspS¹; SuspS¹→S²)
open import Cubical.HITs.Pushout using (inr)
open import Cubical.HITs.SmashProduct using (_⋀_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring; ℤ/2CommRing)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using (Hⁿ[Sⁿ,G]≅G)
open import Sphere.MooreSqProductLaws using (external∙)
import Sphere.S2Product as SP

private
  module P = SP.Generic ℤ/2CommRing (S₊ 2) 2

  coefficientIso : Iso (coHom 2 ℤ/2 (S₊ 2)) (fst ℤ/2)
  coefficientIso = equivToIso (fst (Hⁿ[Sⁿ,G]≅G ℤ/2 1))

opaque
  -- Over ℤ/2 the sphere has exactly one nonzero degree-two class.
  nonzero-sphere-class-is-generator : (u : coHom 2 ℤ/2 (S₊ 2))
    → (u ≡ 0ₕ 2 → ⊥) → u ≡ P.s
  nonzero-sphere-class-is-generator u nz =
    isoFunInjective coefficientIso u P.s
      (coefficient-is-one ∙ sym (SP.generator-normalization ℤ/2CommRing 1))
    where
    coefficient-not-zero : Iso.fun coefficientIso u ≡ fzero → ⊥
    coefficient-not-zero p = nz (isoFunInjective coefficientIso u (0ₕ 2)
      (p ∙ sym (IsGroupHom.pres1 (snd (Hⁿ[Sⁿ,G]≅G ℤ/2 1)))))

    coefficient-is-one : Iso.fun coefficientIso u ≡ fone
    coefficient-is-one = ℤ/2-elim
      {A = λ x → Iso.fun coefficientIso u ≡ x → Iso.fun coefficientIso u ≡ fone}
      (λ p → Empty.rec (coefficient-not-zero p)) (λ p → p)
      (Iso.fun coefficientIso u) refl

  -- This is precisely the sphere coefficient equivalence, not Künneth.
  sphere-cup-coefficient-nonzero : (u : coHom 2 ℤ/2 (S₊ 2))
    → (u ≡ 0ₕ 2 → ⊥) → P.cupCoefficient 2 u ≡ 0ₕ 4 → ⊥
  sphere-cup-coefficient-nonzero u nz p = nz (cong snd
    (isoFunInjective
      (equivToIso (fst (P.Positive.sphereProductGroupEquiv 2)))
      (0ₕ 4 , u) (0ₕ 4 , 0ₕ 2)
      (lUnitₕ 4 (P.cupCoefficient 2 u) ∙ p
       ∙ sym (IsGroupHom.pres1 (snd (P.Positive.sphereProductGroupEquiv 2))))))

  sphere-external-nonzero : (u : S²∙ →∙ EM∙ ℤ/2 2)
    → (ST.∣ fst u ∣₂ ≡ 0ₕ 2 → ⊥)
    → ST.∣ fst (external∙ 2 2 u u) ∣₂ ≡ 0ₕ 4 → ⊥
  sphere-external-nonzero u nz p = sphere-cup-coefficient-nonzero u' nz'
    (sym (cong left-cup (nonzero-sphere-class-is-generator u' nz'))
     ∙ cong (coHomFun {G = ℤ/2} 4 quotient) p)
    where
    changeSphere : Iso (coHom 2 ℤ/2 S²) (coHom 2 ℤ/2 (S₊ 2))
    changeSphere = equivToIso (fst (coHomEquiv {G = ℤ/2} 2 (invIso S²IsoSuspS¹)))

    u' : coHom 2 ℤ/2 (S₊ 2)
    u' = ST.∣ fst u ∘ SuspS¹→S² ∣₂

    nz' : u' ≡ 0ₕ 2 → ⊥
    nz' q = nz (isoFunInjective changeSphere (ST.∣ fst u ∣₂) (0ₕ 2) q)

    left-cup : coHom 2 ℤ/2 (S₊ 2) → coHom 4 ℤ/2 (S₊ 2 × S₊ 2)
    left-cup v = _⌣_ {G'' = ℤ/2Ring} {n = 2} {m = 2}
      (coHomFun {G = ℤ/2} 2 fst v) (coHomFun {G = ℤ/2} 2 snd u')

    quotient : S₊ 2 × S₊ 2 → S²∙ ⋀ S²∙
    quotient (x , y) = inr (SuspS¹→S² x , SuspS¹→S² y)
