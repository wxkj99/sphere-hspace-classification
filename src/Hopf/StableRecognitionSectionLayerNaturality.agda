{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionSectionLayerNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (π; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionWhiteheadNormalization as Normalization
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionWhiteheadLayerNaturality as Pointwise
import Hopf.StableRecognitionLocalCohomologyNaturality as LocalNatural

module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (n q : ℕ) where
  module S = Layers.Family B F n q
  module T = Layers.Family B' F' n q
  module P = Tower.FamilyMap B B' F F' base on-fiber S.M
  module N = Fiber.FamilyMap B B' F F' base on-fiber S.M S.a
  module Point (b : B') = Pointwise.Precompose (F (base b)) (F' b) (on-fiber b) n q
  module Coefficient = LocalNatural.FamilyMap B B' S.Coefficient T.Coefficient base
    (λ b → E.coHomHom {G = ℤ/2} q (on-fiber b))

  layer-map : S.ActualLayer →∙ T.ActualLayer
  layer-map = N.pointed-map

  cochain-map : S.EMSections →∙ T.EMSections
  cochain-map = Coefficient.cochains (suc (suc n))

  -- Fiber-of-sections is compatible with the specified fiber map.  The
  -- path-composition comparison is supplied, rather than declared refl.
  pointwise-square : (z : typ S.ActualLayer) (b : B')
    → Iso.fun T.L.pointwiseIso (fst layer-map z) b
      ≡ fst (Point.layer-map b) (Iso.fun S.L.pointwiseIso z (base b))
  pointwise-square (s , p) b = ΣPathP (refl ,
    cong-∙ (λ t → t b) (P.transition-natural S.a s) (cong (P.pull S.a) p))

  abstract
    layer-natural : ≃∙map T.layer-to-sections ∘∙ layer-map
      ≡ cochain-map ∘∙ ≃∙map S.layer-to-sections
    layer-natural = →∙Homogeneous≡
      (isHomogeneousPi (λ b → isHomogeneousEM {G = T.Coefficient b} (suc (suc n))))
      (funExt λ z → funExt λ b →
        cong (fst (fst (Normalization.MappingLayer.layer-to-EM (F' b) n q)))
          (pointwise-square z b)
        ∙ funExt⁻ (cong fst (Point.layer-natural b))
          (Iso.fun S.L.pointwiseIso z (base b)))

    homotopy-natural : (k : ℕ) (x : π (suc k) S.ActualLayer)
      → fst (πHom k (≃∙map T.layer-to-sections)) (fst (πHom k layer-map) x)
        ≡ fst (πHom k cochain-map) (fst (πHom k (≃∙map S.layer-to-sections)) x)
    homotopy-natural k x =
      sym (Fiber.π-compose k (≃∙map T.layer-to-sections) layer-map x)
      ∙ cong (λ h → fst (πHom k h) x) layer-natural
      ∙ Fiber.π-compose k cochain-map (≃∙map S.layer-to-sections) x

-- Naturality of the actual local-coefficient first-page GroupIso under
-- a simultaneous base map and noninvertible fiber map.
module FirstPageMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (j p q : ℕ) where
  module S = Layers.FirstPage B F j p q
  module T = Layers.FirstPage B' F' j p q
  module N = FamilyMap B B' F F' base on-fiber (j + p) q

  first-page-natural : (x : π (suc (suc j)) S.L.ActualLayer)
    → Iso.fun (fst T.actual-first-page-group)
        (fst (πHom (suc j) N.layer-map) x)
      ≡ fst (N.Coefficient.cohomology p)
        (Iso.fun (fst S.actual-first-page-group) x)
  first-page-natural x =
    cong (Iso.fun (fst (T.H.coefficientGroupIso-sum (suc j) p)))
      (N.homotopy-natural (suc j) x)
    ∙ N.Coefficient.coefficient-sum-natural (suc j) p
      (fst (πHom (suc j) (≃∙map S.L.layer-to-sections)) x)
