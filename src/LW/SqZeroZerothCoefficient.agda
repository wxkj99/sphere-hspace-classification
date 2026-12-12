{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.SqZeroZerothCoefficient where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Empty as Empty using (⊥ ; isProp⊥)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.EilenbergMacLane1 using (emloop)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Connected using (isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
  using (⌣ₖ-0ₖ ; ⌣ₖ-1ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf
  using (RP→EM-ℤ/2-CharacIso)
open import LW.Steenrod.Base using (Sq ; SqTot ; SqIneq)
open import LW.Steenrod.SumTemp2 using (projˣ ; ⌣ₖ₂)
open import LW.CohBase
import LW.SqZeroZerothGeometry as G
open PlusBis

private
  variable ℓ : Level
  E₀ = EM ℤ/2 0
  E₁ = EM ℤ/2 1
  E₂ = EM ℤ/2 2

  cup₁₀ : E₁ → E₀ → E₁
  cup₁₀ = ⌣ₖ₂ {n = 1} {m = 0}
  cup₁₁ : E₁ → E₁ → E₂
  cup₁₁ = ⌣ₖ₂ {n = 1} {m = 1}
  add₁ : E₁ → E₁ → E₁
  add₁ = _+ₖ_ {G = ℤ/2} {n = 1}
  add₂ : E₂ → E₂ → E₂
  add₂ = _+ₖ_ {G = ℤ/2} {n = 2}

open import LW.SqZeroZerothCoefficientCore

Sq₀ : E₁ → E₁
Sq₀ = Sq 1 0 (1 , refl)

SLoopNull : Type
SLoopNull = (y : E₁) → cong (λ u → totalEM 1 u y)
  (emloop (RingStr.1r (snd ℤ/2Ring))) ≡ refl

private
  a : E₁ → E₀
  a y = fst (fst (SqTot 1 y))
  b : E₁ → E₁
  b y = snd (fst (SqTot 1 y))
  c : E₁ → E₂
  c y = snd (SqTot 1 y)
  separate : E₁ → E₂
  separate u = cup₁₁ u (cup₁₀ u (a (0ₖ {G = ℤ/2} 1)))

opaque
  Sq₀-null-separation : Sq₀ ≡ (λ _ → 0ₖ {G = ℤ/2} 1)
    → (u y : E₁) → totalEM 1 u y ≡ add₂ (separate u) (c y)
  Sq₀-null-separation z u y =
    sym (funExt⁻ (Iso.ret (RP→EM-ℤ/2-CharacIso 2) (λ u → totalEM 1 u y)) u)
    ∙ charac₂-inv (a y) (b y) (c y) u
    ∙ cong (λ v → add₂ (cup₁₁ u v) (c y))
        (cong₂ add₁
          (cong (cup₁₀ u) (EM₁→set-constant (hLevelEM ℤ/2 0) a y))
          (sym (middle-projection (SqIneq 1 0 (1 , refl)) (SqTot 1 y))
           ∙ funExt⁻ z y)
         ∙ rUnitₖ {G = ℤ/2} 1 (cup₁₀ u (a (0ₖ {G = ℤ/2} 1))))

  Sq₀-null→S-loop-mere-null : Sq₀ ≡ (λ _ → 0ₖ {G = ℤ/2} 1) → PT.∥ SLoopNull ∥₁
  Sq₀-null→S-loop-mere-null z = PT.map
    (λ q y → G.homotopy-loop-null (λ u → totalEM 1 u y)
      (λ u → add₂ (separate u) (c y))
      (funExt (λ u → Sq₀-null-separation z u y))
      (emloop (RingStr.1r (snd ℤ/2Ring)))
      (cong (cong (λ v → add₂ v (c y))) q))
    (EM₂-loop-mere-null (separate (0ₖ {G = ℤ/2} 1))
      (cong separate (emloop (RingStr.1r (snd ℤ/2Ring)))))

  representative-result : (SLoopNull → ⊥) → {W : Type ℓ} (f : W → E₁)
    → (Sq₀ ≡ idfun E₁) ⊎ (Sq₀ ≡ (λ _ → 0ₖ {G = ℤ/2} 1))
    → SqH 1 0 (1 , refl) ST.∣ f ∣₂ ≡ ST.∣ f ∣₂
  representative-result nonzero f (inl q) =
    cong ST.∣_∣₂ (funExt (λ w → funExt⁻ q (f w)))
  representative-result nonzero f (inr q) =
    Empty.rec (PT.rec isProp⊥ nonzero (Sq₀-null→S-loop-mere-null q))

  SqH-zero-deg1-from-S-loop : (SLoopNull → ⊥)
    → {W : Type ℓ} (y : H 1 W) → SqH 1 0 (1 , refl) y ≡ y
  SqH-zero-deg1-from-S-loop nonzero = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ f → PT.rec (ST.squash₂ _ _) (representative-result nonzero f)
      (EM₁-map-dichotomy Sq₀))
