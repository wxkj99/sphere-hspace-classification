{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelSmashProductNull where

-- In the bottom EM bidegree the implemented integral bilinear product
-- detects nullity of the WHOLE pointed smash map. This avoids assuming
-- a tensor presentation of the homotopy group of the smash.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; SmashAdjIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω≃∙; ΩfunExtIso)
open import Cubical.Homotopy.Group.Base using (πGr; πHom; 1π)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Tactics.NatSolver
import Cubical.HITs.SetTruncation as ST
import Sphere.EMHom as Null
import Hopf.BoundedKunnethConnectivity as Connectivity
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionSmashIntegralPairing as Pairing
import Hopf.StableRecognitionSmashLoopRepresentatives as Representatives

loops-truncated : (k t : ℕ) (Z : Pointed₀)
  → isOfHLevel (k + t) (typ Z) → isOfHLevel t (typ ((Ω^ k) Z))
loops-truncated zero t Z truncated = truncated
loops-truncated (suc k) t Z truncated = isOfHLevelPath' t
  (loops-truncated k (suc t) Z
    (subst (λ r → isOfHLevel r (typ Z)) (sym (+-suc k t)) truncated)) _ _

transpose-equivalence : (Y Z : Pointed₀) (k : ℕ)
  → (Ω^ k) (Y →∙ Z ∙) ≃∙ (Y →∙ (Ω^ k) Z ∙)
transpose-equivalence Y Z zero = idEquiv _ , refl
transpose-equivalence Y Z (suc k) = compEquiv∙
  (Ω≃∙ (transpose-equivalence Y Z k))
  (isoToEquiv (ΩfunExtIso Y ((Ω^ k) Z)) , refl)

transpose-coordinate : (Y Z : Pointed₀) (k : ℕ)
  → ≃∙map (transpose-equivalence Y Z k) ≡ Mapping.transpose Y Z k
transpose-coordinate Y Z zero = refl
transpose-coordinate Y Z (suc k) = cong (Mapping.At.step Y ((Ω^ k) Z) ∘∙_)
  (cong Ω→ (transpose-coordinate Y Z k))

module At (C D : AbGroup ℓ-zero) (n j : ℕ) (Z : Pointed₀)
  (truncated : isOfHLevel (6 + (n + j)) (typ Z))
  (μ : EM∙ C (suc (suc n)) ⋀∙ EM∙ D (suc (suc j)) →∙ Z) where
  private
    k = suc (suc n)
    l = suc (suc j)
    X = EM∙ C k
    Y = EM∙ D l
    module M = Mapping.Smash X Y Z μ
    module P = Pairing.At X Y Z μ n j
    module R = Representatives.At X Y Z μ n j
    coordinate = Pairing.loop-coordinate Z k j

    right-height : 6 + (n + j) ≡ k + (4 + j)
    right-height = solveℕ!

    mapping-height : 6 + (n + j) ≡ (4 + n) + l
    mapping-height = solveℕ!

    right-truncated : isOfHLevel (4 + j) (typ ((Ω^ k) Z))
    right-truncated = loops-truncated k (4 + j) Z
      (subst (λ r → isOfHLevel r (typ Z)) right-height truncated)

    mapping-truncated : isOfHLevel (4 + n) (Y →∙ Z)
    mapping-truncated = Connectivity.pointed-maps-truncated (4 + n) l Y Z
      (isConnectedEM {G' = D} l)
      (subst (λ r → isOfHLevel r (typ Z)) mapping-height truncated)

  ProductsZero : Type
  ProductsZero = (x : fst (πGr (suc n) X)) (y : fst (πGr (suc j) Y))
    → P.product x y ≡ 1π (suc (suc P.degree))

  module From (vanishes : ProductsZero) where
    private
      right-π-zero : (p : typ ((Ω^ k) X)) → Null.π-zero (suc j) (fst (M.adjoint k) p)
      right-π-zero p y = isoFunInjective (fst coordinate) _ _
        (sym (R.on-first p y) ∙ vanishes ST.∣ p ∣₂ y
         ∙ sym (IsGroupHom.pres1 (snd coordinate)))

      right-null : (p : typ ((Ω^ k) X))
        → fst (M.adjoint k) p ≡ const∙ Y ((Ω^ k) Z)
      right-null p = Null.EM-Ωⁿ-zero→null D (suc j) ((Ω^ k) Z)
        right-truncated (fst (M.adjoint k) p)
        (Null.π-zero→Ω-zero (suc j) right-truncated
          (fst (M.adjoint k) p) (right-π-zero p))

      transpose-isEquiv : isEquiv (fst (Mapping.transpose Y Z k))
      transpose-isEquiv = subst isEquiv (cong fst (transpose-coordinate Y Z k))
        (snd (fst (transpose-equivalence Y Z k)))

      left-loops-null : Ω^→ k M.curried ≡ const∙ ((Ω^ k) X) ((Ω^ k) (Y →∙ Z ∙))
      left-loops-null = constantPointed≡ (Ω^→ k M.curried) (funExt λ p →
        isoFunInjective (equivToIso (fst (Mapping.transpose Y Z k) , transpose-isEquiv)) _ _
          (right-null p ∙ sym (snd (Mapping.transpose Y Z k))))

      left-null : M.curried ≡ const∙ X (Y →∙ Z ∙)
      left-null = Null.EM-Ωⁿ-zero→null C (suc n) (Y →∙ Z ∙)
        mapping-truncated M.curried left-loops-null

      curry-constant : Iso.fun SmashAdjIso (const∙ (X ⋀∙ Y) Z)
        ≡ const∙ X (Y →∙ Z ∙)
      curry-constant = constantPointed≡ _ (funExt λ x → constantPointed≡ _ refl)

    opaque
      null : μ ≡ const∙ (X ⋀∙ Y) Z
      null = isoFunInjective SmashAdjIso μ (const∙ (X ⋀∙ Y) Z)
        (left-null ∙ sym curry-constant)
