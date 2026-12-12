{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPageVanishing where

-- Physical-coordinate consequences of the actual derived exact couple.
-- Zero initial cells remain zero, and a cell with two zero neighbours
-- survives by the specified quotient class, not an arbitrary isomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedCoordinates as Coordinates
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionDerivedVanishing as Vanishing
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionIntegralModules as Integral
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (compose; linear-equivalence)
import Hopf.StableRecognitionWindowCollapse as Collapse

initial-center : ∀ {M s p q} → Coordinates M s p q → Coordinates M 0 p q
initial-center {s = s} c .Coordinates.a = source-stage s (Coordinates.a c)
initial-center {s = s} c .Coordinates.k = homotopy-index s (Coordinates.k c)
initial-center {s = s} {q = q} c .Coordinates.stage =
  cong (_+ q) (+-zero (source-stage s (Coordinates.a c)) ∙ source-stage-formula s (Coordinates.a c))
  ∙ Coordinates.stage c
initial-center {s = s} {p = p} {q = q} c .Coordinates.degree =
  cong (_+ (p + q + 3)) (+-zero (homotopy-index s (Coordinates.k c))
    ∙ homotopy-index-formula s (Coordinates.k c)) ∙ Coordinates.degree c

module At (B : Type) (F : B → Type) (D : ℕ) where
  module P = Finite.At B F D
  module V = Vanishing.Pages P.S.initial
  module G = Grid.FiniteGrid {ℓ = ℓ-zero} Integral.ℤRing

  from-initial : (s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
    → isContr (fst (P.page 0 p q)) → isContr (fst (P.page s p q))
  from-initial s p q pages total small = V.E-from-center s
    (Coordinates.a c) (Coordinates.k c)
    (isOfHLevelRespectEquiv 0 (fst (linear-equivalence (P.coordinate (initial-center c)))) small)
    where
    c : Coordinates (offset D) s p q
    c = Coordinates.selected D s p q pages total

  module Survive (s p q : ℕ) (pages : suc s ≤ guard D) (total : p + q ≤ guard D)
    (upper-small : isContr (fst (G.incoming s (P.page s) p q)))
    (lower-small : isContr (fst (G.outgoing s (P.page s) p q))) where
    module Step = P.Step s p q pages total
    module W = Collapse.At Step.Concrete.actual-window upper-small lower-small

    to-previous : LinearIso (P.page (suc s) p q) (P.page s p q)
    to-previous = compose (inverse Step.next-page-coordinates) W.coordinates

    retained : fst (P.page s p q) → fst (P.page (suc s) p q)
    retained = fst (LinearIso.backward to-previous)

    retained-value : (v : fst (P.page s p q))
      → fst (LinearIso.forward to-previous) (retained v) ≡ v
    retained-value = LinearIso.section to-previous

    actual-cycle-class : (v : fst (P.page s p q))
      → retained v ≡ fst (LinearIso.forward Step.next-page-coordinates)
        (W.H.cycle-class (v , W.down-zero v))
    actual-cycle-class v = refl
