{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelRemainingTermNext where

-- Exact next-page representatives for the fixed actual Phi maps.
-- The only outstanding input here is the next page's left-unit law;
-- no representatives, products, quotient maps or degree coordinates
-- are supplied by a caller.  The final consumer supplies the actual
-- unit theorem proved for this very finite product family.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionExactCoupleCoordinates using (LinearIso)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelNamedTermsSupport as Support
import Hopf.StableRecognitionBorelRepresentatives as Representatives
import Hopf.StableRecognitionBorelRemainingBasis as Remaining
import Hopf.StableRecognitionBorelRemainingTerms as Terms
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelActualTermRetention as Retention
import Hopf.StableRecognitionBorelCycleDegreeCoordinates as Move
import Hopf.StableRecognitionBorelPackedDegreeCoordinates as Packed

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module T = Named.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module Current = Actual.At m positive Q k (<-weaken pages)
    module Next = Actual.At m positive Q (suc k) pages
    module E = Evaluation.At m positive Q (suc k) pages
    module Value = E.WithProducts Next.products
    module U = Units.At m positive D
    module Retained = Retention.At m positive Q k pages
    module Supported = Support.At m positive Q
    support : (t : T.T.Term) → Supported.Active (suc k) t → Retained.Supported t
    support T.T.one active = active
    support (T.T.X due a) active = active
    support (T.T.Y a) active = active
    support (u T.T.⊗ v) active = support u (fst active) , support v (snd active)
    module Coordinates = Move.Over.At Integral.ℤRing (guard D) k
      (P.page k) (P.page (suc k))
      (λ p q bound → P.Step.differential k p q pages bound)
      (λ p q bound → P.Step.next-page-coordinates k p q pages bound)
    module Pack = Packed.At (λ p q → fst (P.page (suc k) p q))

  module WithUnit
    (left-unit : (p q : ℕ) (total : p + q ≤ guard D)
      (v : fst (P.page (suc k) p q))
      → Bilinear.value (Next.products 0 0 p q total) (U.unit (suc k) pages) v ≡ v) where
    private
      module Normal = Value.WithUnit left-unit

    module Cell (p q : ℕ) (total : p + q ≤ guard D) where
      private
        module R = Representatives.Step A.B.pool k p q
        module Basis = Remaining.At A.B.pool k p q
        module Quote = Terms.At m positive Q k p q
        module C = Current.Cell p q total
        module N = Next.Cell p q total
        module W = P.Step k p q pages total

        raw-bound : (b : R.A.Next.C.Basis)
          → T.T.p (Quote.expression b) + T.T.q (Quote.expression b) ≤ guard D
        raw-bound b = C.expression-bound (Basis.basis b)

        active : (b : R.A.Next.C.Basis) → Retained.Supported (Quote.expression b)
        active b = support (Quote.expression b) (Quote.supported b)

        raw-cycle : (b : R.A.Next.C.Basis)
          → Homology.Cycles.H₁ (P.Step.Concrete.actual-window k
              (T.T.p (Quote.expression b)) (T.T.q (Quote.expression b)) pages (raw-bound b))
        raw-cycle b = Retained.cycle (Quote.expression b) (active b) (raw-bound b)

      cycle : R.A.Next.C.Basis → Homology.Cycles.H₁ W.Concrete.actual-window
      cycle b = Coordinates.move (raw-bound b) total
        (C.p-position (Basis.basis b)) (C.q-position (Basis.basis b)) (raw-cycle b)

      current-value : (b : R.A.Next.C.Basis) → fst (cycle b) ≡ C.value (Basis.basis b)
      current-value b = Coordinates.current-value (raw-bound b) total
          (C.p-position (Basis.basis b)) (C.q-position (Basis.basis b)) (raw-cycle b)
        ∙ cong (subst2 (λ p q → fst (P.page k p q))
            (C.p-position (Basis.basis b)) (C.q-position (Basis.basis b)))
          (Retained.current-value (Quote.expression b) (active b) (raw-bound b))

      next-value : (b : R.A.Next.C.Basis)
        → N.value b ≡ fst (LinearIso.forward W.next-page-coordinates)
          (Homology.cycle-class W.Concrete.actual-window (cycle b))
      next-value b = sym (Pack.agree
          (Normal.packed-same (Quote.same b) (raw-bound b) (N.expression-bound b))
          (C.p-position (Basis.basis b)) (C.q-position (Basis.basis b))
          (N.p-position b) (N.q-position b))
        ∙ Coordinates.retained (raw-bound b) total
          (C.p-position (Basis.basis b)) (C.q-position (Basis.basis b)) (raw-cycle b)
          (Next.evaluate (Quote.expression b) (raw-bound b))
          (Retained.next-value (Quote.expression b) (active b) (raw-bound b))

      -- Once the actual differential squares give a WindowMap, its
      -- specified model representatives agree with the cycles above.
      module WithWindowMap (f : WindowMap R.C.actual-window W.Concrete.actual-window)
        (center : (v : fst (R.M.page k p q))
          → fst (WindowMap.center-map f) v ≡ fst (Current.map p q) v) where
        private
          module F = InducedWindow f

          representative-value : (b : R.A.Next.C.Basis)
            → fst (fst F.cycle-map (R.remaining-basis-cycle b)) ≡ fst (cycle b)
          representative-value b = center (fst (R.remaining-basis-cycle b))
            ∙ cong (λ h → fst h (fst (R.remaining-basis-cycle b))) (Current.map-bounded p q total)
            ∙ cong (fst C.map) (Basis.source-value b)
            ∙ C.on-single (Basis.basis b) ∙ sym (current-value b)

        on-representative : (b : R.A.Next.C.Basis)
          → fst (LinearIso.forward W.next-page-coordinates)
            (Homology.cycle-class W.Concrete.actual-window
              (fst F.cycle-map (R.remaining-basis-cycle b))) ≡ N.value b
        on-representative b = cong (λ z → fst (LinearIso.forward W.next-page-coordinates)
              (Homology.cycle-class W.Concrete.actual-window z))
            (F.HV.Cycles.cycle-path (representative-value b))
          ∙ sym (next-value b)
