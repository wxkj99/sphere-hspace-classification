{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadOffsetAdditiveInverseGrid where

-- The whole inverse comparison uses the literal amount + M offset.
-- All three window maps and the next map are the SAME global family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
import Cubical.HITs.SetQuotients as SQ
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionDerivedIndices using (Coordinates)
open import Hopf.StableRecognitionMappingCoefficients using (height; height-sum)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionOffsetCoordinates as Shift
import Hopf.StableRecognitionOffsetCoordinateDecision as Decision
import Hopf.StableRecognitionOffsetFiniteGrid as Grid
import Hopf.StableRecognitionWhiteheadOffsetInverseGrid as Inverse
import Hopf.StableRecognitionWindowMapComposition as Composition
import Hopf.StableRecognitionWindowPathCoordinates as Paths
import Hopf.StableRecognitionGridPathCoordinates as GridPaths

module At (B : Type) (F : B → Type) (amount M : ℕ) where
  private
    module I = Inverse.At B F amount M
    module P = Paths.Over Integral.ℤRing
    module GP = GridPaths.Over Integral.ℤRing

    grid-back : (s : ℕ) → Grid.At.page B F (amount + M) s
      ≡ Grid.At.page B F (height amount M) s
    grid-back s = cong (λ K → Grid.At.page B F K s) (sym (height-sum amount M))

    coordinate-map : (s : ℕ) → Grid.G.GridMap
      (Grid.At.page B F (amount + M) s) (Grid.At.page B F (height amount M) s)
    coordinate-map s = GP.map (grid-back s)

  map : (s p q : ℕ) → LeftModuleHom (Grid.At.page B F (amount + M) s p q)
    (Grid.At.page B F M s p q)
  map s p q = compLeftModuleHom (coordinate-map s p q) (I.map s p q)

  equivalence : ∀ {s p q} (c : Coordinates M s p q) → isEquiv (fst (map s p q))
  equivalence {s} {p} {q} c = snd (compEquiv
    (fst (linear-equivalence (path-iso (cong (λ E → E p q) (grid-back s)))))
    (fst (I.map s p q) , I.equivalence c))

  comparison : ℕ → Grid.G.Comparison
  comparison s .Grid.G.Comparison.source = Grid.At.page B F (amount + M) s
  comparison s .Grid.G.Comparison.target = Grid.At.page B F M s
  comparison s .Grid.G.Comparison.map = map s

  module Step (s p q : ℕ) (c : Coordinates M (suc s) p q) where
    private
      module Low = Grid.At.Step B F M s p q c
      module High = Grid.At.Step B F (height amount M) s p q (Shift.shift-height amount c)
      module Sum = Grid.At.Step B F (amount + M) s p q (Shift.shift amount c)
      module IS = I.Step s p q c

      Index : Type
      Index = Σ[ K ∈ ℕ ] Coordinates K (suc s) p q

      window-at : Index → Window {R = Integral.ℤRing}
      window-at (K , coordinate) = Grid.At.Step.Concrete.actual-window B F K s p q coordinate

      page-at : Index → LeftModule Integral.ℤRing ℓ-zero
      page-at (K , _) = Grid.At.page B F K (suc s) p q

      next-at : (j : Index) → LeftModuleHom (Homology.H-module (window-at j)) (page-at j)
      next-at (K , coordinate) = LinearIso.forward
        (Grid.At.Step.next-page-coordinates B F K s p q coordinate)

      index-path : Path Index (height amount M , Shift.shift-height amount c)
        (amount + M , Shift.shift amount c)
      index-path = ΣPathP (height-sum amount M ,
        isProp→PathP (λ _ → Decision.is-prop) _ _)

      path-back : WindowMap Sum.Concrete.actual-window High.Concrete.actual-window
      path-back = P.map (cong window-at (sym index-path))

      composite : WindowMap Sum.Concrete.actual-window Low.Concrete.actual-window
      composite = Composition.compose path-back IS.window-map

      upper-value : ∀ x → fst (WindowMap.upper-map composite) x
        ≡ fst (Grid.G.incoming-map s (map s) p q) x
      upper-value x = cong (fst (Grid.G.incoming-map s (I.map s) p q))
        (P.upper-value (cong window-at (sym index-path)) x
          ∙ GP.incoming-value (grid-back s) s p q x)
        ∙ sym (GP.incoming-compose s (coordinate-map s) (I.map s) p q x)

      center-value : ∀ x → fst (WindowMap.center-map composite) x ≡ fst (map s p q) x
      center-value x = cong (fst (I.map s p q))
        (P.center-value (cong window-at (sym index-path)) x)

      lower-value : ∀ x → fst (WindowMap.lower-map composite) x
        ≡ fst (Grid.G.outgoing-map s (map s) p q) x
      lower-value x = cong (fst (Grid.G.outgoing-map s (I.map s) p q))
        (P.lower-value (cong window-at (sym index-path)) x
          ∙ GP.outgoing-value (grid-back s) s p q x)
        ∙ sym (GP.outgoing-compose s (coordinate-map s) (I.map s) p q x)

    window-map : WindowMap Sum.Concrete.actual-window Low.Concrete.actual-window
    window-map .WindowMap.upper-map = Grid.G.incoming-map s (map s) p q
    window-map .WindowMap.center-map = map s p q
    window-map .WindowMap.lower-map = Grid.G.outgoing-map s (map s) p q
    window-map .WindowMap.upper-square x =
      sym (center-value (fst (Window.up Sum.Concrete.actual-window) x))
      ∙ WindowMap.upper-square composite x
      ∙ cong (fst (Window.up Low.Concrete.actual-window)) (upper-value x)
    window-map .WindowMap.lower-square x =
      sym (lower-value (fst (Window.down Sum.Concrete.actual-window) x))
      ∙ WindowMap.lower-square composite x
      ∙ cong (fst (Window.down Low.Concrete.actual-window)) (center-value x)

    module H = InducedWindow window-map

    private
      module CH = InducedWindow composite
      module PH = InducedWindow path-back
      module Natural = Reindex (λ j → Homology.H-module (window-at j)) page-at next-at

      homology-value : (x : CH.HW.H) → fst CH.homology-map x ≡ fst H.homology-map x
      homology-value = SQ.elimProp (λ _ → SQ.squash/ _ _)
        (λ x → cong H.HV.cycle-class (H.HV.Cycles.cycle-path (center-value (fst x))))

      path-next : (x : PH.HW.H)
        → fst (coordinate-map (suc s) p q) (fst (LinearIso.forward Sum.next-page-coordinates) x)
          ≡ fst (LinearIso.forward High.next-page-coordinates) (fst PH.homology-map x)
      path-next x = sym (Natural.forward-natural (sym index-path) x)
        ∙ cong (fst (LinearIso.forward High.next-page-coordinates))
          (sym (P.homology-value (cong window-at (sym index-path)) x))

    source-next = linear-equivalence Sum.next-page-coordinates
    target-next = linear-equivalence Low.next-page-coordinates

    next-square : (x : H.HW.H)
      → fst (map (suc s) p q) (fst (fst source-next) x)
        ≡ fst (fst target-next) (fst H.homology-map x)
    next-square x = cong (fst (I.map (suc s) p q)) (path-next x)
      ∙ IS.next-square (fst PH.homology-map x)
      ∙ cong (fst (fst target-next))
        (sym (P.compose-value path-back IS.window-map x) ∙ homology-value x)

    step : Grid.G.CellStep s p q (comparison s) (comparison (suc s))
    step .Grid.G.CellStep.source-differential = Sum.differential
    step .Grid.G.CellStep.target-differential = Low.differential
    step .Grid.G.CellStep.upper-square = WindowMap.upper-square window-map
    step .Grid.G.CellStep.lower-square = WindowMap.lower-square window-map
    step .Grid.G.CellStep.source-next = source-next
    step .Grid.G.CellStep.target-next = target-next
    step .Grid.G.CellStep.next-square = next-square

    next-on-cycle : (x : H.HW.Cycles.H₁)
      → fst (map (suc s) p q) (fst (fst source-next) (H.HW.cycle-class x))
        ≡ fst (fst target-next) (H.HV.cycle-class (fst H.cycle-map x))
    next-on-cycle x = next-square (H.HW.cycle-class x)
