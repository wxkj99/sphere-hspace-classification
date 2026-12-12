{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashLoopFirst where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; SmashAdjIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionPointedMappingNaturality as Natural
import Hopf.StableRecognitionLoopReassociation as Reassociate

adjoint-step : (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) (k : ℕ)
  → Mapping.Smash.adjoint X Y Z μ (suc k)
    ≡ Mapping.At.step Y ((Ω^ k) Z) ∘∙ Ω→ (Mapping.Smash.adjoint X Y Z μ k)
adjoint-step X Y Z μ k =
  ∘∙-assoc (Mapping.At.step Y ((Ω^ k) Z))
    (Ω→ (Mapping.transpose Y Z k)) (Ω→ (Ω^→ k (Mapping.Smash.curried X Y Z μ)))
  ∙ cong (Mapping.At.step Y ((Ω^ k) Z) ∘∙_)
      (sym (Ω→∘∙ (Mapping.transpose Y Z k) (Ω^→ k (Mapping.Smash.curried X Y Z μ))))

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) where
  private
    module P = Mapping.Smash X Y Z μ

  loop-first : Ω X ⋀∙ Y →∙ Ω Z
  loop-first = Iso.inv SmashAdjIso (P.adjoint 1)

  private
    module L = Mapping.Smash (Ω X) Y (Ω Z) loop-first

  curried : L.curried ≡ P.adjoint 1
  curried = Iso.sec SmashAdjIso (P.adjoint 1)

  -- The input order is fixed.  These maps merely reassociate repeated
  -- loops, and the original sphere/loop coordinate is treated later.
  opaque
    adjoint : (k : ℕ)
      → post∘∙ Y (Reassociate.map k Z) ∘∙ L.adjoint k
        ≡ P.adjoint (suc k) ∘∙ Reassociate.map k X
    adjoint zero = →∙Homogeneous≡ (isHomogeneous→∙ (isHomogeneousPath _ _))
      (funExt λ p → →∙Homogeneous≡ (isHomogeneousPath _ _)
        (cong (λ h → fst (fst h p)) curried))
    adjoint (suc k) =
      cong (post∘∙ Y (Reassociate.map (suc k) Z) ∘∙_)
        (adjoint-step (Ω X) Y (Ω Z) loop-first k)
      ∙ sym (∘∙-assoc (post∘∙ Y (Reassociate.map (suc k) Z))
        (Mapping.At.step Y ((Ω^ k) (Ω Z))) (Ω→ (L.adjoint k)))
      ∙ cong (_∘∙ Ω→ (L.adjoint k))
        (sym (Natural.Post.step Y ((Ω^ k) (Ω Z)) ((Ω^ (suc k)) Z) (Reassociate.map k Z)))
      ∙ ∘∙-assoc (Mapping.At.step Y ((Ω^ (suc k)) Z))
        (Ω→ (post∘∙ Y (Reassociate.map k Z))) (Ω→ (L.adjoint k))
      ∙ cong (Mapping.At.step Y ((Ω^ (suc k)) Z) ∘∙_)
        (sym (Ω→∘∙ (post∘∙ Y (Reassociate.map k Z)) (L.adjoint k)))
      ∙ cong (λ h → Mapping.At.step Y ((Ω^ (suc k)) Z) ∘∙ Ω→ h) (adjoint k)
      ∙ cong (Mapping.At.step Y ((Ω^ (suc k)) Z) ∘∙_)
        (Ω→∘∙ (P.adjoint (suc k)) (Reassociate.map k X))
      ∙ sym (∘∙-assoc (Mapping.At.step Y ((Ω^ (suc k)) Z))
        (Ω→ (P.adjoint (suc k))) (Ω→ (Reassociate.map k X)))
      ∙ cong (_∘∙ Reassociate.map (suc k) X) (sym (adjoint-step X Y Z μ (suc k)))
