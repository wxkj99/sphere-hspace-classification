{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelDerivedMap where

-- The actual family map on selected physical pages, with its actual
-- differential square.  All coordinate changes use the same finite
-- EM offset; no map between unrelated offset models is presumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedBoundaryCoordinates as Edge
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionDerivedTowerMap as Maps
import Hopf.StableRecognitionIndexedCoupleMap as Natural
import Hopf.StableRecognitionIntegralModules as Integral

module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (D : ℕ) where
  module S = Finite.At B F D
  module T = Finite.At B' F' D
  module M = Maps.FamilyMap B B' F F' base on-fiber (offset D)

  map : (r p q : ℕ) → LeftModuleHom (S.page r p q) (T.page r p q)
  map r p q = M.E-map r (Coordinates.stage-index D r p q) (Coordinates.loop-index D r p q)

  private
    Index : Type
    Index = ℕ × ℕ
    module Reindexed (r : ℕ) = Reindex
      (λ (z : Index) → S.S.E r (fst z) (snd z))
      (λ (z : Index) → T.S.E r (fst z) (snd z))
      (λ z → M.E-map r (fst z) (snd z))

    coordinate-path : ∀ {r p q} (c : Coordinates (offset D) r p q)
      → (Coordinates.stage-index D r p q , Coordinates.loop-index D r p q)
        ≡ (Coordinates.a c , Coordinates.k c)
    coordinate-path c i = Edge.selected-a c i , Edge.selected-k c i

  coordinate-natural : ∀ {r p q} (c : Coordinates (offset D) r p q) (v : fst (S.page r p q))
    → fst (LinearIso.forward (T.coordinate c)) (fst (map r p q) v)
      ≡ fst (M.E-map r (Coordinates.a c) (Coordinates.k c)) (fst (LinearIso.forward (S.coordinate c)) v)
  coordinate-natural {r} c v = sym (Reindexed.forward-natural r (coordinate-path c) v)

  coordinate-inverse-natural : ∀ {r p q} (c : Coordinates (offset D) r p q)
    (v : fst (S.S.E r (Coordinates.a c) (Coordinates.k c)))
    → fst (map r p q) (fst (LinearIso.backward (S.coordinate c)) v)
      ≡ fst (LinearIso.backward (T.coordinate c)) (fst (M.E-map r (Coordinates.a c) (Coordinates.k c)) v)
  coordinate-inverse-natural {r} c = Reindexed.backward-natural r (coordinate-path c)

  module Cell (r p q : ℕ) (pages : suc r ≤ guard D) (total : p + q ≤ guard D) where
    module Source = S.Step r p q pages total
    module Target = T.Step r p q pages total
    module N = Natural.OnMap (M.page-map r)

    native-map : WindowMap Source.native Target.native
    native-map = N.Next.window-map (Coordinates.a Source.next-position) (Coordinates.k Source.next-position)

    module H = InducedWindow native-map
    module SH = Homology Source.native
    module TH = Homology Target.native

    on-native-cycle : (z : SH.Cycles.H₁)
      → fst (map (suc r) p q) (fst (LinearIso.backward Source.next-coordinate) (SH.cycle-class z))
        ≡ fst (LinearIso.backward Target.next-coordinate) (TH.cycle-class (fst H.cycle-map z))
    on-native-cycle z = coordinate-inverse-natural Source.next-position (SH.cycle-class z)

  module Arrow (r a b : ℕ) (pages : suc r ≤ guard D)
    (total : (a + suc (suc r)) + b ≤ guard D) where
    module Source = S.Step r (a + suc (suc r)) b pages total
    module Target = T.Step r (a + suc (suc r)) b pages total
    module N = Natural.OnMap (M.page-map r)

    source-position : Coordinates (offset D) r a (b + suc r)
    source-position = Coordinates.incoming Source.next-position a refl

    center-position : Coordinates (offset D) r (a + suc (suc r)) b
    center-position = Coordinates.center Source.next-position

    native-map : WindowMap Source.native Target.native
    native-map = N.Next.window-map (Coordinates.a Source.next-position) (Coordinates.k Source.next-position)

    source-differential : LeftModuleHom (S.page r a (b + suc r)) (S.page r (a + suc (suc r)) b)
    source-differential = compLeftModuleHom (LinearIso.forward (S.coordinate source-position))
      (compLeftModuleHom (Window.up Source.native) (LinearIso.backward Source.center-coordinate))

    target-differential : LeftModuleHom (T.page r a (b + suc r)) (T.page r (a + suc (suc r)) b)
    target-differential = compLeftModuleHom (LinearIso.forward (T.coordinate source-position))
      (compLeftModuleHom (Window.up Target.native) (LinearIso.backward Target.center-coordinate))

    differential-natural : (v : fst (S.page r a (b + suc r)))
      → fst (map r (a + suc (suc r)) b) (fst source-differential v)
        ≡ fst target-differential (fst (map r a (b + suc r)) v)
    differential-natural v = coordinate-inverse-natural center-position
        (fst (Window.up Source.native) (fst (LinearIso.forward (S.coordinate source-position)) v))
      ∙ cong (fst (LinearIso.backward Target.center-coordinate))
        (WindowMap.upper-square native-map (fst (LinearIso.forward (S.coordinate source-position)) v))
      ∙ cong (λ w → fst (LinearIso.backward Target.center-coordinate) (fst (Window.up Target.native) w))
        (sym (coordinate-natural source-position v))
