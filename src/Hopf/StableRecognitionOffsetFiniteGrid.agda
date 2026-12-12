{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionOffsetFiniteGrid where

-- The actual finite-grid window at any offset with an exact coordinate
-- witness.  Boundary neighbors remain actual modules; missing
-- first-quadrant neighbors are handled by the proved geometric
-- contractibility, just as in DerivedFinitePages.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose; linear-equivalence)
import Hopf.StableRecognitionWindowCoordinates as Windows
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionPageBoundaryCoordinates as Boundaries
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedTowerPages as Actual
import Hopf.StableRecognitionDerivedTowerVanishing as Vanishing
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedBoundaryCoordinates as Edge
import Hopf.StableRecognitionWhiteheadOffsetPhysicalPages as Physical

module G = Grid.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing

module At (B : Type) (F : B → Type) (M : ℕ) where
  private
    module S = Actual.Sections B F M
    module V = Vanishing.Sections B F M
    module Bound = Boundaries.Over Integral.ℤRing
    module Reindexed = Windows.Over Integral.ℤRing

  page : ℕ → G.Grid
  page = Physical.Sections.page B F M

  coordinate : ∀ {s p q} (c : Coordinates M s p q)
    → LinearIso (page s p q) (S.E s (Coordinates.a c) (Coordinates.k c))
  coordinate = Physical.Sections.coordinate B F

  module Step (s p q : ℕ) (c : Coordinates M (suc s) p q) where
    private
      a = Coordinates.a c
      k = Coordinates.k c

    native : Window {R = Integral.ℤRing}
    native = S.window s a k

    upper-coordinate : LinearIso (G.incoming s (page s) p q) (Window.upper native)
    upper-coordinate = Bound.incoming s (page s) p q (Window.upper native)
      (λ b position → coordinate (Coordinates.incoming c b position))
      (λ absent → V.below-column s a (suc (suc k)) (Edge.incoming-below c (<-asym' absent)))

    center-coordinate : LinearIso (page s p q) (Window.center native)
    center-coordinate = coordinate (Coordinates.center c)

    lower-coordinate : LinearIso (G.outgoing s (page s) p q) (Window.lower native)
    lower-coordinate = Bound.outgoing s (page s) p q (Window.lower native)
      (λ b position → coordinate (Coordinates.outgoing c b position))
      (λ absent → V.above-height s (suc (s + suc (s + a))) k (Edge.outgoing-above c (<-asym' absent)))

    next-coordinate : LinearIso (page (suc s) p q) (Homology.H-module native)
    next-coordinate = coordinate c

    module Concrete = Reindexed.At s (page s) p q native upper-coordinate center-coordinate lower-coordinate

    differential : G.Differential s (page s) p q
    differential = Concrete.differential

    next-page-coordinates : LinearIso Concrete.Forward.HW.H-module (page (suc s) p q)
    next-page-coordinates = compose Concrete.homology-coordinates (inverse next-coordinate)
