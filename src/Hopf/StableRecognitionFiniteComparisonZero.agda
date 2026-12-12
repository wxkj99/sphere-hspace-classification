{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteComparisonZero where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Ring
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonReverse as Reverse
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded

-- The unit cell is preserved by the ACTUAL homology comparison, since
-- both neighbouring first-quadrant terms are zero.  Thus the stable
-- unit is proved from the initial unit comparison, rather than erased
-- together with the positive-degree contractible terms.
module Over {ℓ : Level} (R : Ring ℓ) where
  private
    module G = Grid.FiniteGrid {ℓ = ℓ} R
    module V = Reverse.Reverse {ℓ = ℓ} R
    module B = Bounded.Bounded {ℓ = ℓ} R

  zero-survives : ∀ {D s C n} (positive : zero < D) (pages : G.Pages D s C n)
    → isEquiv (fst (G.Comparison.map C 0 0))
    → isEquiv (fst (G.Comparison.map (V.terminal pages) 0 0))
  zero-survives positive G.done initial = initial
  zero-survives positive (G.next step rest) initial = zero-survives positive rest
    (G.CellStep.next-equivalence (step 0 0 zero-≤ positive) initial
      (λ y → PT.∣ y , refl ∣₁) (λ x y p → p))

  stable : ∀ {D s C n} (positive : zero < D) (pages : G.Pages D s C n)
    → isEquiv (fst (G.Comparison.map C 0 0))
    → ((p q : ℕ) → p + q ≤ D → zero < p + q
      → isEquiv (fst (G.Comparison.map (V.terminal pages) p q)))
    → V.Stable pages
  stable positive pages initial nonzero zero zero total = zero-survives positive pages initial
  stable positive pages initial nonzero zero (suc q) total = nonzero 0 (suc q) total zero-<suc
  stable positive pages initial nonzero (suc p) q total = nonzero (suc p) q total zero-<suc

  bounded : ∀ {D C n} (positive : zero < D) (pages : G.Pages D 0 C n)
    → B.InitialCoordinates D C
    → isEquiv (fst (G.Comparison.map C 0 0))
    → ((p q : ℕ) → p + q ≤ D → zero < p + q
      → isEquiv (fst (G.Comparison.map (V.terminal pages) p q)))
    → ((k : ℕ) (bound : suc k ≤ D) → V.CoherentAtBottom k bound pages)
    → B.BottomThrough D C
  bounded positive pages coordinates initial nonzero coherent =
    B.bounded-reverse pages coordinates initial (stable positive pages initial nonzero) coherent
