{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelOutgoingBasisEvaluation where

-- Each actual model outgoing basis vector is evaluated in its genuine
-- decision-selected cell. The model out-backward, the same global Phi,
-- and the term's displayed degree paths all give the same value.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionBorelGradedHomology using (freeModule)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionGridPositiveCoordinates as Positive
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGrid as Model
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelDifferentialBasisTerms as BasisTerms
import Hopf.StableRecognitionBorelTermDifferentialSums as Sums
import Hopf.StableRecognitionBorelTermOutgoingCoordinates as Quoted

private
  output-shape : (p b k : ℕ) → (p + suc (suc k)) + b ≡ suc (p + (b + suc k))
  output-shape p b k = solveℕ!

module At (m : ℕ) (positive : 0 < m) (Q k : ℕ)
  (pages : suc k ≤ guard (suc Q)) (p q : ℕ) (total : suc (p + q) ≤ guard (suc Q)) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module P = Pages.At (typ B) (Path.At.Fiber B) D
    module M = Model.Model A.B.pool
    module W = M.Page.Cell k p q
    module C = M.Page.Coordinate k p q
    ls = Count.labels (suc k) (Count.advance k A.B.pool)
    module Basis = BasisTerms.At k ls p q
    module T = Named.At m positive Q
    module Phi = Actual.At m positive Q k (<-weaken pages)
    module Current = Phi.Cell p q (<-weaken total)
    module G = Grid.FiniteGrid Integral.ℤRing
    module Pos = Positive.Over Integral.ℤRing
    module S = Sums.Over.At Integral.ℤRing A.Index A.fiber-weight (guard D) k (P.page k) Phi.evaluate
    module Quote = Quoted.Over.At Integral.ℤRing A.Index A.fiber-weight (guard D) k (P.page k) Phi.evaluate

  term-bound : (b : W.C.Basis)
    → suc (T.T.p (T.actual k (fst b)) + T.T.q (T.actual k (fst b))) ≤ guard D
  term-bound b = subst (_≤ guard D)
    (sym (cong suc (cong₂ _+_ (Current.p-position b) (Current.q-position b)))) total

  target-total : (z : W.R.Basis) → (p + suc (suc k)) + Basis.target-row z ≤ guard D
  target-total z = subst (_≤ guard D)
    (sym (output-shape p (Basis.target-row z) k ∙ cong (λ q → suc (p + q)) (Basis.row-position z))) total

  private
    module Target (z : W.R.Basis) = Phi.Cell (p + suc (suc k)) (Basis.target-row z) (target-total z)
    source-coordinate : (z : W.R.Basis)
      → LinearIso (G.outgoing k (M.page k) p q) (M.page k (p + suc (suc k)) (Basis.target-row z))
    source-coordinate z = Pos.outgoing k (M.page k) p q (Basis.positive z)
    target-coordinate : (z : W.R.Basis)
      → LinearIso (G.outgoing k (P.page k) p q) (P.page k (p + suc (suc k)) (Basis.target-row z))
    target-coordinate z = Pos.outgoing k (P.page k) p q (Basis.positive z)

  value : W.R.Basis → fst (G.outgoing k (P.page k) p q)
  value z = fst (LinearIso.backward (target-coordinate z)) (Target.value z (Basis.target z))

  lower-map : LeftModuleHom (freeModule W.R.Basis) (G.outgoing k (P.page k) p q)
  lower-map = compLeftModuleHom C.out-backward (G.outgoing-map k Phi.map p q)

  on-single : (z : W.R.Basis) → fst lower-map (single z) ≡ value z
  on-single z = cong (fst (G.outgoing-map k Phi.map p q)) (Basis.outgoing-coordinate z)
    ∙ sym (LinearIso.retract (target-coordinate z) _)
    ∙ cong (fst (LinearIso.backward (target-coordinate z)))
      (sym (Pos.outgoing-natural k (M.page k) (P.page k) Phi.map p q (Basis.positive z)
          (fst (LinearIso.backward (source-coordinate z)) (single (Basis.target z))))
        ∙ cong (fst (Phi.map (p + suc (suc k)) (Basis.target-row z)))
          (LinearIso.section (source-coordinate z) (single (Basis.target z)))
        ∙ cong (λ f → fst f (single (Basis.target z)))
          (Phi.map-bounded (p + suc (suc k)) (Basis.target-row z) (target-total z))
        ∙ Target.on-single z (Basis.target z))

  entry-coordinate : (b : W.C.Basis) (z : W.R.Basis)
    (up : S.D.Up (T.actual k (fst b)) (T.actual k (fst z)))
    → subst2 (λ p q → fst (G.outgoing k (P.page k) p q))
        (Current.p-position b) (Current.q-position b)
        (S.entry (T.actual k (fst b)) (term-bound b) (T.actual k (fst z)) up)
      ≡ value z
  entry-coordinate b z up = Quote.entry (T.actual k (fst b)) (T.actual k (fst z)) (term-bound b) up
    p q (Current.p-position b) (Current.q-position b) (Basis.target-row z) (Basis.row-position z)
    (Target.p-position z (Basis.target z)) (Target.q-position z (Basis.target z))
    (Target.expression-bound z (Basis.target z))
