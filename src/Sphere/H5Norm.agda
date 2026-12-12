{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.H5Norm where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Algebra.CommRing using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Cohomology.EilenbergMacLane.Base using (coHom; coHomGr)
open import Sphere.CoverPushout using (E)
import Sphere.CoverCohomology as Cover

ℤ-coefficient-equiv : AbGroupEquiv (CommRing→AbGroup ℤCommRing) ℤAbGroup
ℤ-coefficient-equiv = idEquiv _ , makeIsGroupHom (λ _ _ → refl)

ℤ-coefficient-path : CommRing→AbGroup ℤCommRing ≡ ℤAbGroup
ℤ-coefficient-path = fst (AbGroupPath _ _) ℤ-coefficient-equiv

opaque
  H5-E-ℤAb : AbGroupEquiv (coHomGr 5 ℤAbGroup E) (ℤAbGroup/ 2)
  H5-E-ℤAb = subst (λ G → AbGroupEquiv (coHomGr 5 G E) (ℤAbGroup/ 2))
    ℤ-coefficient-path Cover.H5-E-ℤ

v : coHom 5 ℤAbGroup E
v = invEq (fst H5-E-ℤAb) fone
