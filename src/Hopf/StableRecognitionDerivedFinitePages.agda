{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedFinitePages where

-- Actual geometric pages in the finite comparison grid. The arithmetic
-- selector is interpreted only under a proved coordinate equation.
-- Every required center/neighbor in the total-degree-D argument lies
-- in the D+2 collar; no outgoing target is deleted at the D boundary.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose; linear-equivalence)
import Hopf.StableRecognitionWindowCoordinates as WindowCoordinates
import Hopf.StableRecognitionPageBoundaryCoordinates as Boundaries
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedTowerPages as Actual
import Hopf.StableRecognitionDerivedTowerVanishing as Vanishing
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedBoundaryCoordinates as Edge

module G = Grid.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing
module Bound = Boundaries.Over Integral.ℤRing
module Reindexed = WindowCoordinates.Over Integral.ℤRing

module At (B : Type) (F : B → Type) (D : ℕ) where
  module S = Actual.Sections B F (offset D)
  module V = Vanishing.Sections B F (offset D)

  page : ℕ → G.Grid
  page s p q = S.E s (Coordinates.stage-index D s p q) (Coordinates.loop-index D s p q)

  coordinate : ∀ {s p q} (c : Coordinates (offset D) s p q)
    → LinearIso (page s p q) (S.E s (Coordinates.a c) (Coordinates.k c))
  coordinate {s} c = path-iso (cong₂ (S.E s) (Edge.selected-a c) (Edge.selected-k c))

  module Step (s p q : ℕ) (pages : suc s ≤ guard D) (total : p + q ≤ guard D) where
    next-position : Coordinates (offset D) (suc s) p q
    next-position = Coordinates.selected D (suc s) p q pages total

    private
      a = Coordinates.a next-position
      k = Coordinates.k next-position

    native : Window {R = Integral.ℤRing}
    native = S.window s a k

    upper-coordinate : LinearIso (G.incoming s (page s) p q) (Window.upper native)
    upper-coordinate = Bound.incoming s (page s) p q (Window.upper native)
      (λ b position → coordinate (Coordinates.incoming next-position b position))
      (λ absent → V.below-column s a (suc (suc k))
        (Edge.incoming-below next-position (<-asym' absent)))

    center-coordinate : LinearIso (page s p q) (Window.center native)
    center-coordinate = coordinate (Coordinates.center next-position)

    lower-coordinate : LinearIso (G.outgoing s (page s) p q) (Window.lower native)
    lower-coordinate = Bound.outgoing s (page s) p q (Window.lower native)
      (λ b position → coordinate (Coordinates.outgoing next-position b position))
      (λ absent → V.above-height s (suc (s + suc (s + a))) k
        (Edge.outgoing-above next-position (<-asym' absent)))

    next-coordinate : LinearIso (page (suc s) p q) (Homology.H-module native)
    next-coordinate = coordinate next-position

    module Concrete = Reindexed.At s (page s) p q native
      upper-coordinate center-coordinate lower-coordinate

    differential : G.Differential s (page s) p q
    differential = Concrete.differential

    -- The forward map is the native quotient map followed by the exact
    -- selected-coordinate decoder, and not an unspecified isomorphism.
    next-page-coordinates : LinearIso Concrete.Forward.HW.H-module (page (suc s) p q)
    next-page-coordinates = compose Concrete.homology-coordinates (inverse next-coordinate)

    next-page-equivalence : LeftModuleEquiv Concrete.Forward.HW.H-module (page (suc s) p q)
    next-page-equivalence = linear-equivalence next-page-coordinates
