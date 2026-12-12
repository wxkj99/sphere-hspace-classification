{-# OPTIONS --safe --cubical #-}
module Sphere.MooreFinal where

open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Sphere.MooreAlgebra using (TwoM₄NonNull)
open import Sphere.MooreTwo using (M′∙)
open import Sphere.MooreSqGeometryBase using (P→RP²∙)
open import Sphere.MooreSqSuspension using (sphere-double)
open import Sphere.MooreFinalAssembly using (assemble)
open import Sphere.MooreFinalSmash using (smash-maps-isEquiv)
open import Sphere.MooreFinalRP using (RP-maps-isEquiv)
open import Sphere.MooreFinalCofibre using (cofibre-smash-maps-isEquiv)

opaque
  twoM₄-nonnull : TwoM₄NonNull
  twoM₄-nonnull = assemble
    (smash-maps-isEquiv P→RP²∙ RP-maps-isEquiv
      (EM∙ ℤ/2 4) (isHomogeneousEM {G = ℤ/2} 4))
    (cofibre-smash-maps-isEquiv (sphere-double 0) M′∙
      (EM∙ ℤ/2 6) (isHomogeneousEM {G = ℤ/2} 6))
