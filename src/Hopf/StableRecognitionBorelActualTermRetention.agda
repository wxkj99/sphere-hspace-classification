{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualTermRetention where

-- All products and all retained atoms below are the actual ones.
-- Consequently every supported named word has a specified geometric
-- cycle and the original next-page quotient evaluates the SAME word.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
open import Hopf.StableRecognitionSignedWindowPairing
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelPageRetainedLeaves as Leaves
import Hopf.StableRecognitionBorelTermPropagation as Propagation
import Hopf.StableRecognitionFinitePageWindowPairingBounds as Pairing

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module T = Named.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module Current = Evaluation.At m positive Q k (<-weaken pages)
    module Next = Evaluation.At m positive Q (suc k) pages
    module Phi = Actual.At m positive Q k (<-weaken pages)
    module PhiNext = Actual.At m positive Q (suc k) pages
    module U = Units.At m positive D
    module L = Leaves.At m positive Q k pages
    module Data = Propagation.Over.At Integral.ℤRing A.Index A.fiber-weight (guard D) k
      (P.page k) (P.page (suc k))
      (λ p q bound → P.Step.differential k p q pages bound)
      (λ p q bound → P.Step.next-page-coordinates k p q pages bound)
      (U.unit k (<-weaken pages)) (U.unit (suc k) pages)
      Current.x-value Next.x-value Current.y-value Next.y-value
      Phi.products PhiNext.products
    module Pair (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D) =
      Pairing.At (typ B) (Path.At.Fiber B) D k pages p q r u total
        (Data.left-bound p q r u total) (Data.right-bound p q r u total)
    module Cycles (p q r u : ℕ) (total : (p + r) + (q + u) ≤ guard D) =
      FromSigned (Pair.pairing p q r u total)
    module WithPairing = Data.WithPairing
      (λ p q r u total → Cycles.pairing p q r u total)
      (λ p q r u total x y → Pair.center-value p q r u total (fst x) (fst y))
      (λ p q r u total x y → sym (Pair.homology-is-next p q r u total x y))
    module Result = WithPairing.WithLeaves (λ a → suc k ≤ A.offset a)
      L.unit-leaf L.x-leaf L.y-leaf

  Supported : T.T.Term → Type
  Supported = Result.Supported

  cycle : (t : T.T.Term) → Supported t → (bound : T.T.p t + T.T.q t ≤ guard D)
    → Homology.Cycles.H₁ (P.Step.Concrete.actual-window k (T.T.p t) (T.T.q t) pages bound)
  cycle = Result.cycle

  current-value : (t : T.T.Term) (active : Supported t)
    (bound : T.T.p t + T.T.q t ≤ guard D)
    → fst (cycle t active bound) ≡ Phi.evaluate t bound
  current-value = Result.current-value

  next-value : (t : T.T.Term) (active : Supported t)
    (bound : T.T.p t + T.T.q t ≤ guard D)
    → PhiNext.evaluate t bound
      ≡ fst (LinearIso.forward (P.Step.next-page-coordinates k (T.T.p t) (T.T.q t) pages bound))
        (Homology.cycle-class (P.Step.Concrete.actual-window k (T.T.p t) (T.T.q t) pages bound)
          (cycle t active bound))
  next-value = Result.propagate
