{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionGridKernelCoordinates where

-- Glue the incoming boundary kernel at a bottom cell to the outgoing
-- cycle kernel at its source.  The actual coordinate maps are built
-- here; only the equality of the two actual differential arrows is
-- consumed.  No surjectivity of either kernel is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Ring using (Ring)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow
open import Bott.Algebra.TwoTermChainComparison
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionFiniteComparison using (equiv-injective)
open import Hopf.StableRecognitionFiniteComparisonReverse using (MapCoordinates)
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonNaturality as Natural
import Hopf.StableRecognitionGridPositiveCoordinates as Positive

module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid R
    module P = Positive.Over R

  module At (s a : ℕ) (C N : G.Comparison)
    (bottom : G.CellStep s (a + suc (suc s)) 0 C N)
    (source : G.CellStep s a (suc s) C N) where
    private
      module C = G.Comparison C
      module B = G.CellStep bottom
      module S = G.CellStep source
      module F = InducedWindow B.window-map
      module H = InducedWindow S.window-map
      module K = Induced F.boundary-chain

    source-in = P.incoming s C.source (a + suc (suc s)) 0 (a , refl)
    target-in = P.incoming s C.target (a + suc (suc s)) 0 (a , refl)
    source-out = P.outgoing s C.source a (suc s) (0 , refl)
    target-out = P.outgoing s C.target a (suc s) (0 , refl)

    SourceArrow : Type ℓ
    SourceArrow = (x : fst (G.incoming s C.source (a + suc (suc s)) 0))
      → fst (G.Differential.up B.source-differential) x
        ≡ fst (LinearIso.forward source-out)
          (fst (G.Differential.down S.source-differential) (fst (LinearIso.forward source-in) x))

    TargetArrow : Type ℓ
    TargetArrow = (x : fst (G.incoming s C.target (a + suc (suc s)) 0))
      → fst (G.Differential.up B.target-differential) x
        ≡ fst (LinearIso.forward target-out)
          (fst (G.Differential.down S.target-differential) (fst (LinearIso.forward target-in) x))

    module FromArrows (source-arrow : SourceArrow) (target-arrow : TargetArrow) where
      source-chain : ChainMap F.HW.boundary-complex H.HW.lower-complex
      source-chain .ChainMap.map₁ = LinearIso.forward source-in
      source-chain .ChainMap.map₀ = compLeftModuleHom F.HW.Cycles.cycle-inclusion (LinearIso.backward source-out)
      source-chain .ChainMap.square x = cong (fst (LinearIso.backward source-out)) (source-arrow x)
        ∙ LinearIso.retract source-out
          (fst (G.Differential.down S.source-differential) (fst (LinearIso.forward source-in) x))

      target-chain : ChainMap F.HV.boundary-complex H.HV.lower-complex
      target-chain .ChainMap.map₁ = LinearIso.forward target-in
      target-chain .ChainMap.map₀ = compLeftModuleHom F.HV.Cycles.cycle-inclusion (LinearIso.backward target-out)
      target-chain .ChainMap.square x = cong (fst (LinearIso.backward target-out)) (target-arrow x)
        ∙ LinearIso.retract target-out
          (fst (G.Differential.down S.target-differential) (fst (LinearIso.forward target-in) x))

      private
        module Coordinates = Natural.KernelSquare F.boundary-chain H.lower-chain source-chain target-chain
          (snd (fst (linear-equivalence source-in))) (snd (fst (linear-equivalence target-in)))
          (λ x y p → F.HW.Cycles.cycle-path
            (equiv-injective (snd (fst (linear-equivalence (inverse source-out)))) (fst x) (fst y) p))
          (λ x y p → F.HV.Cycles.cycle-path
            (equiv-injective (snd (fst (linear-equivalence (inverse target-out)))) (fst x) (fst y) p))
          (P.incoming-natural s C.source C.target C.map (a + suc (suc s)) 0 (a , refl))

      coordinates : MapCoordinates (fst K.H₁-map) (fst H.cycle-map)
      coordinates = Coordinates.coordinates

      left-value = Coordinates.left-value
      right-value = Coordinates.right-value
