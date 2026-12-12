module Hopf.SuspendedDetectorParity where

open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.SuspendedDetector as Lift
import Hopf.SuspendedDetectorOutput as Out
import Hopf.TestCoefficientInputs as Inputs
open import Hopf.SuspendedDetectorPolynomial public using (EvenRow)
import Hopf.SuspendedDetectorPolynomial as Poly

module FromRow (row : EvenRow) where
  open Poly.FromRow row public using (primary)

  bottom-small : ∀ k (high : 3 ≤ k) → Out.At.BottomSmall k high
  bottom-small k high = Poly.FromRow.small-at row k (≤-trans (≤-suc ≤-sucℕ) high)

  bottom-nonzero : ∀ k (high : 3 ≤ k) → Out.At.BottomNonzero k high
  bottom-nonzero k high = Poly.FromRow.nonzero-at row k (≤-trans (≤-suc ≤-sucℕ) high)

  module At (k : ℕ) (high : 3 ≤ k) where
    module I = Inputs.At k high
    pairs : PT.∥ I.LiftPair ∥₁
    pairs = Lift.At.pairs k high (primary k)
    small : I.Small
    small = Out.At.small k high (bottom-small k high)
    nonzero : I.Nonzero
    nonzero = Out.At.nonzero k high (bottom-nonzero k high)
