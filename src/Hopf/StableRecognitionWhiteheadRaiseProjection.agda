{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseProjection where

-- The specified Whitehead height-raise preserves the actual cover
-- projection.  Both the full pointed square and its original recursive
-- pi/Omega coordinate are retained for coefficient normalization.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π; πHom)
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLooping as Looping
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionFiberNaturality as Compose

module Cover (Y : Pointed₀) (a : ℕ) where
  private
    module W = Tower.At Y
    module L = Tower.At (Ω Y)
    module C = Looping.CoverLoop Y a

  projection : Ω→ (W.projection (suc a)) ∘∙ ≃∙map C.to-loops ≡ L.projection a
  projection = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ z → sym (rUnit _) ∙ C.projects z)

module MappingAt (A : Type) (M a : ℕ) where
  private
    module S = Tower.At (Mapping.Mapping A M)
    module T = Tower.At (Mapping.Mapping A (suc M))
    module R = Looping.MappingTower A M
    module C = Looping.CoverLoop (Mapping.Mapping A (suc M)) a
    module Coefficient = Looping.TowerEquivalence R.coefficients

  mapping-raise : Mapping.Mapping A M →∙ Ω (Mapping.Mapping A (suc M))
  mapping-raise = ≃∙map (invEquiv∙ (Mapping.At.step A M))

  projection : Ω→ (T.projection (suc a)) ∘∙ ≃∙map (R.raise a)
    ≡ mapping-raise ∘∙ S.projection a
  projection = sym (∘∙-assoc (Ω→ (T.projection (suc a)))
      (≃∙map C.to-loops) (≃∙map (Coefficient.level a)))
    ∙ cong (_∘∙ ≃∙map (Coefficient.level a)) (Cover.projection (Mapping.Mapping A (suc M)) a)
    ∙ Coefficient.projects a

  cover-coordinate : (n : ℕ) → π (suc n) (S.space∙ a)
    → π (suc (suc n)) (T.space∙ (suc a))
  cover-coordinate n x = Iso.fun (fst (Reassociate.group-coordinate n (T.space∙ (suc a))))
    (fst (πHom n (≃∙map (R.raise a))) x)

  mapping-coordinate : (n : ℕ) → π (suc n) (Mapping.Mapping A M)
    → π (suc (suc n)) (Mapping.Mapping A (suc M))
  mapping-coordinate n x = Iso.fun (fst (Reassociate.group-coordinate n (Mapping.Mapping A (suc M))))
    (fst (πHom n mapping-raise) x)

  group-square : (n : ℕ) (x : π (suc n) (S.space∙ a))
    → fst (πHom (suc n) (T.projection (suc a))) (cover-coordinate n x)
      ≡ mapping-coordinate n (fst (πHom n (S.projection a)) x)
  group-square n x = sym (Reassociate.group-natural n (T.projection (suc a))
      (fst (πHom n (≃∙map (R.raise a))) x))
    ∙ cong (Iso.fun (fst (Reassociate.group-coordinate n (Mapping.Mapping A (suc M)))))
      (sym (Compose.π-compose n (Ω→ (T.projection (suc a))) (≃∙map (R.raise a)) x)
        ∙ cong (λ h → fst (πHom n h) x) projection
        ∙ Compose.π-compose n mapping-raise (S.projection a) x)
