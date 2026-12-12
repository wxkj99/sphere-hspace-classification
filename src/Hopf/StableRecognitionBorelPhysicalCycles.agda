{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPhysicalCycles where

-- The actual family map sends concrete physical-grid cycles to cycles,
-- and the selected next-page map is exactly the quotient of this map.
-- Native coordinate round trips are removed using the specified LinearIso.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionBorelDerivedMap as Maps

module FamilyMap (B B' : Type) (F : B → Type) (F' : B' → Type)
  (base : B' → B) (on-fiber : (b : B') → F' b → F (base b)) (D : ℕ) where
  private
    module M = Maps.FamilyMap B B' F F' base on-fiber D

  module Cell (r p q : ℕ) (pages : suc r ≤ guard D) (total : p + q ≤ guard D) where
    private
      module C = M.Cell r p q pages total
    module S = Homology C.Source.Concrete.actual-window
    module T = Homology C.Target.Concrete.actual-window

    physical-cycle : S.Cycles.H₁ → T.Cycles.H₁
    physical-cycle z = fst C.Target.Concrete.Backward.cycle-map
      (fst C.H.cycle-map (fst C.Source.Concrete.Forward.cycle-map z))

    physical-value : (z : S.Cycles.H₁)
      → fst (physical-cycle z) ≡ fst (M.map r p q) (fst z)
    physical-value z = cong (fst (LinearIso.backward C.Target.center-coordinate))
      (sym (M.coordinate-natural (Coordinates.center C.Source.next-position) (fst z)))
      ∙ LinearIso.retract C.Target.center-coordinate (fst (M.map r p q) (fst z))

    on-physical-cycle : (z : S.Cycles.H₁)
      → fst (M.map (suc r) p q)
          (fst (LinearIso.forward C.Source.next-page-coordinates) (S.cycle-class z))
        ≡ fst (LinearIso.forward C.Target.next-page-coordinates) (T.cycle-class (physical-cycle z))
    on-physical-cycle z = C.on-native-cycle (fst C.Source.Concrete.Forward.cycle-map z)
      ∙ cong (fst (LinearIso.backward C.Target.next-coordinate))
        (cong C.TH.cycle-class (C.TH.Cycles.cycle-path
          (sym (LinearIso.section C.Target.center-coordinate
            (fst (fst C.H.cycle-map (fst C.Source.Concrete.Forward.cycle-map z)))))))
