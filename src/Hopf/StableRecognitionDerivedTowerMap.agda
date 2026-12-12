{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedTowerMap where

-- Every actual map of type families acts on every finite derived page.
-- The initial three squares are the actual geometric LES squares,
-- including the connecting-map normalization (and its loop signs).

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (πHom)
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionFiberNaturality as Fiber
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionIndexedCoupleMap as Natural

module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (M : ℕ) where
  module S = Pages.Sections B F M
  module T = Pages.Sections B' F' M
  module P = Tower.FamilyMap B B' F F' base on-fiber M
  module N (a : ℕ) = Fiber.FamilyMap B B' F F' base on-fiber M a
  module J (a : ℕ) = Boundary.FamilyMap B B' F F' base on-fiber M a

  initial-map : Natural.IndexedMap S.initial T.initial
  initial-map .Natural.IndexedMap.D-map a k = Integral.linear (πHom (suc k) (P.pull a , refl))
  initial-map .Natural.IndexedMap.E-map a k = Integral.linear (πHom (suc k) (N.pointed-map a))
  initial-map .Natural.IndexedMap.i-square a k x = sym (N.descend-square a (suc k) x)
  initial-map .Natural.IndexedMap.j-square a k x = J.homotopy-boundary-square a (suc k) x
  initial-map .Natural.IndexedMap.k-square a k x = sym (N.include-square a (suc k) x)

  page-map : (s : ℕ) → Natural.IndexedMap (S.page s) (T.page s)
  page-map s = Natural.iterate-map s initial-map

  D-map : (s a k : ℕ) → LeftModuleHom (S.D s a k) (T.D s a k)
  D-map s = Natural.IndexedMap.D-map (page-map s)

  E-map : (s a k : ℕ) → LeftModuleHom (S.E s a k) (T.E s a k)
  E-map s = Natural.IndexedMap.E-map (page-map s)

  -- No page map is an unspecified comparison: the successor E map is
  -- exactly the native map of the actual kernel/image quotient.
  next-E-map : (s a k : ℕ)
    → E-map (suc s) a k ≡ Natural.OnMap.E'-map (page-map s) a k
  next-E-map s a k = refl
