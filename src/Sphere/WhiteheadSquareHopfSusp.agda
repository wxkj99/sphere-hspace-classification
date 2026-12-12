{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.WhiteheadSquareHopfSusp where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat
open import Cubical.Data.Fin using (fzero; fone; isSetFin)
open import Cubical.Data.Unit
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMapπ')
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using (_⌣_)
open import Sphere.Endgame using (ν₄)
import Sphere.LInput as L
import Sphere.SuspCup as SC
import Sphere.WhiteheadSquareHopfOne as Mod2One
open import Sphere.WhiteheadSquareAxioms using (H; suspend-class; suspend-representative)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv; suspensionEquiv-formula)
open import Sphere.WhiteheadSquareHopfBase

opaque
  suspension-class-square-zero : (Z : Pointed₀) (x : H 3 (typ Z))
    → _⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} (suspend-class 3 x) (suspend-class 3 x)
      ≡ 0ₕ 8 {G = ℤ/2}
  suspension-class-square-zero Z = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → cong ST.∣_∣₂ (SC.SuspCupVanish ℤ/2Ring 4 4
      (suspend-representative 3 f) (suspend-representative 3 f) refl refl))

  suspension-square-zero : (Z : Pointed₀) (x : H 4 (Susp (typ Z)))
    → _⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = ℤ/2}
  suspension-square-zero Z x =
    cong₂ (_⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4}) representative representative
    ∙ suspension-class-square-zero Z y
    where
    E : H 3 (typ Z) ≃ H 4 (Susp (typ Z))
    E = fst (suspensionEquiv 2 Z)
    y : H 3 (typ Z)
    y = invEq E x
    representative : x ≡ suspend-class 3 y
    representative = sym (secEq E x) ∙ suspensionEquiv-formula 2 Z y

  suspended-cofibre-square-zero : (f : S₊∙ 6 →∙ S₊∙ 3)
    → (x : H 4 (cofib (suspFun (fst f))))
    → _⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = ℤ/2}
  suspended-cofibre-square-zero f = subst
    (λ A → (x : H 4 A) → _⌣_ {G'' = ℤ/2Ring} {n = 4} {m = 4} x x ≡ 0ₕ 8 {G = ℤ/2})
    (sym (isoToPath (L.cofibre-suspension (fst f))))
    (suspension-square-zero (cofib (fst f) , inl tt))

  h₂-suspFun : (f : S₊∙ 6 →∙ S₊∙ 3) → h₂-raw (suspFun∙ (fst f)) ≡ fzero
  h₂-suspFun f = cong (fst (fst (β-equiv (suspFun∙ (fst f)))))
    (suspended-cofibre-square-zero f (α (suspFun∙ (fst f))))
    ∙ IsGroupHom.pres1 (snd (β-equiv (suspFun∙ (fst f))))

  h₂-suspension : (x : π' 6 (S₊∙ 3)) → h₂ (suspMapπ' 5 x) ≡ fzero
  h₂-suspension = ST.elim (λ _ → isProp→isSet (isSetFin _ _))
    (λ f → cong h₂-raw (L.suspMap≡suspFun 5 f) ∙ h₂-suspFun f)

  h₂-ν : h₂ ν₄ ≡ fone
  h₂-ν = cong h₂ (sym Mod2One.ν₄-class)
    ∙ witness→h₂-one Mod2One.ν-map Mod2One.ν-map-cup-witness
