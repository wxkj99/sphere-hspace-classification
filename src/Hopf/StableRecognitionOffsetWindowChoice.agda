{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetWindowChoice where

-- Changing an exact physical coordinate witness induces an actual
-- window map.  Its three underlying grid maps are identity, and its
-- quotient action preserves the specified next-page decoder.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionOffsetCoordinateDecision as Decision
import Hopf.StableRecognitionWindowPathCoordinates as Paths

module At (B : Type) (F : B → Type) (M s p q : ℕ)
  (c d : Coordinates M (suc s) p q) where
  private
    module C = Grid.At.Step B F M s p q c
    module D = Grid.At.Step B F M s p q d
    module P = Paths.Over Integral.ℤRing

    window-at : Coordinates M (suc s) p q → Window {R = Integral.ℤRing}
    window-at e = Grid.At.Step.Concrete.actual-window B F M s p q e

    coordinate-path : c ≡ d
    coordinate-path = Decision.is-prop c d

    window-path : C.Concrete.actual-window ≡ D.Concrete.actual-window
    window-path = cong window-at coordinate-path

    next-at : (e : Coordinates M (suc s) p q)
      → LeftModuleHom (Homology.H-module (window-at e)) (Grid.At.page B F M (suc s) p q)
    next-at e = LinearIso.forward (Grid.At.Step.next-page-coordinates B F M s p q e)

    module N = Reindex (λ e → Homology.H-module (window-at e))
      (λ _ → Grid.At.page B F M (suc s) p q) next-at

  map : WindowMap C.Concrete.actual-window D.Concrete.actual-window
  map = P.map window-path

  center-value : ∀ x → fst (WindowMap.center-map map) x ≡ x
  center-value x = P.center-value window-path x
    ∙ cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (Grid.At.page B F M s p q))

  upper-value : ∀ x → fst (WindowMap.upper-map map) x ≡ x
  upper-value x = P.upper-value window-path x
    ∙ cong (λ e → fst (LinearIso.forward e) x)
      (path-iso-refl (Grid.G.incoming s (Grid.At.page B F M s) p q))

  lower-value : ∀ x → fst (WindowMap.lower-map map) x ≡ x
  lower-value x = P.lower-value window-path x
    ∙ cong (λ e → fst (LinearIso.forward e) x)
      (path-iso-refl (Grid.G.outgoing s (Grid.At.page B F M s) p q))

  next-value : (x : Homology.H C.Concrete.actual-window)
    → fst (LinearIso.forward D.next-page-coordinates) (fst (InducedWindow.homology-map map) x)
      ≡ fst (LinearIso.forward C.next-page-coordinates) x
  next-value x = cong (fst (LinearIso.forward D.next-page-coordinates)) (P.homology-value window-path x)
    ∙ N.forward-natural coordinate-path x
    ∙ cong (λ e → fst (LinearIso.forward e) (fst (LinearIso.forward C.next-page-coordinates) x))
      (path-iso-refl (Grid.At.page B F M (suc s) p q))
