{-# OPTIONS --safe --cubical #-}
module Sphere.MooreFinalAssembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Empty using (⊥)
open import Cubical.HITs.Pushout using (cofib∙)
open import Cubical.HITs.SmashProduct using (_⋀∙_; _⋀_; _⋀→_; _⋀→∙_)
open import Cubical.HITs.Susp using (Susp; Susp∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (coHomRed; coHomFun∙; 0ₕ∙)
open import Sphere.Steenrod.Base using (SqRed; SqRed-forget)
open import Sphere.MooreAlgebra using (TwoM₄NonNull)
open import Sphere.MooreTwo using (M′∙)
open import Sphere.MooreSqCofibre using (K∙; twoM₄-nonnull-from-Sq²)
open import Sphere.MooreSqSuspension using (P∙; sphere-double)
open import Sphere.MooreSqGeometry using
  (P→RP²∙; cofibre-smash-comparison∙; P-smash-M′; K-smash-double)
open import Sphere.MooreSqStable using
  (σ²; Sq²-σ²-nonzero; forget-Sq²-nonzero)
open import Sphere.MooreSqProduct using
  (RP²-smash; z; Sq²-z-is-top-product)
open import Sphere.MooreSqCollapse using (top-product-nonzero)
open import Sphere.MooreFinalTransport using
  (SqRed-pullback-nonzero; SqRed-equiv-pullback-nonzero)

rPP : (P∙ ⋀∙ P∙) →∙ RP²-smash
rPP = P→RP²∙ ⋀→∙ P→RP²∙

D : Pointed₀
D = cofib∙ (sphere-double 0 ⋀→ idfun∙ M′∙)

c : D →∙ (P∙ ⋀∙ M′∙)
c = cofibre-smash-comparison∙ (sphere-double 0) M′∙

module Assembly
  (firstInput : isEquiv (λ (g : RP²-smash →∙ EM∙ ℤ/2 4) → g ∘∙ rPP))
  (secondInput : isEquiv (λ (g : (P∙ ⋀∙ M′∙) →∙ EM∙ ℤ/2 6) → g ∘∙ c))
  where

  opaque
    zPP : coHomRed 2 ℤ/2 (P∙ ⋀∙ P∙)
    zPP = coHomFun∙ {G = ℤ/2} 2 rPP z

    nonzeroZ : SqRed {n = 2} 2 z ≡ 0ₕ∙ 4 {G = ℤ/2} → ⊥
    nonzeroZ p = top-product-nonzero
      (sym Sq²-z-is-top-product ∙ sym (SqRed-forget {n = 2} 2 z)
       ∙ cong (ST.map fst) p)

    nonzeroPP : SqRed {n = 2} 2 zPP ≡ 0ₕ∙ 4 {G = ℤ/2} → ⊥
    nonzeroPP = SqRed-pullback-nonzero rPP 2 2 firstInput z nonzeroZ

    xV : coHomRed 4 ℤ/2 (Susp∙ (Susp (P∙ ⋀ P∙)))
    xV = σ² (P∙ ⋀∙ P∙) zPP

    nonzeroV : SqRed {n = 4} 2 xV ≡ 0ₕ∙ 6 {G = ℤ/2} → ⊥
    nonzeroV = Sq²-σ²-nonzero (P∙ ⋀∙ P∙) zPP nonzeroPP

    xW : coHomRed 4 ℤ/2 (P∙ ⋀∙ M′∙)
    xW = coHomFun∙ {G = ℤ/2} 4 (≃∙map P-smash-M′) xV

    nonzeroW : SqRed {n = 4} 2 xW ≡ 0ₕ∙ 6 {G = ℤ/2} → ⊥
    nonzeroW = SqRed-equiv-pullback-nonzero P-smash-M′ 4 2 xV nonzeroV

    xD : coHomRed 4 ℤ/2 D
    xD = coHomFun∙ {G = ℤ/2} 4 c xW

    nonzeroD : SqRed {n = 4} 2 xD ≡ 0ₕ∙ 6 {G = ℤ/2} → ⊥
    nonzeroD = SqRed-pullback-nonzero c 4 2 secondInput xW nonzeroW

    xK : coHomRed 4 ℤ/2 K∙
    xK = coHomFun∙ {G = ℤ/2} 4 (≃∙map K-smash-double) xD

    nonzeroK : SqRed {n = 4} 2 xK ≡ 0ₕ∙ 6 {G = ℤ/2} → ⊥
    nonzeroK = SqRed-equiv-pullback-nonzero K-smash-double 4 2 xD nonzeroD

opaque
  assemble : isEquiv (λ (g : RP²-smash →∙ EM∙ ℤ/2 4) → g ∘∙ rPP)
    → isEquiv (λ (g : (P∙ ⋀∙ M′∙) →∙ EM∙ ℤ/2 6) → g ∘∙ c)
    → TwoM₄NonNull
  assemble firstInput secondInput =
    twoM₄-nonnull-from-Sq² (ST.map fst xK)
      (forget-Sq²-nonzero K∙ xK nonzeroK)
    where
    open Assembly firstInput secondInput
