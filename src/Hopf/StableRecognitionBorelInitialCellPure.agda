{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialCellPure where

-- The original zero-page Cell.value at an arbitrary model basis has
-- the transported ordinary value of its actual named term.  Keeping
-- the basis variable here avoids expanding a concrete monomial inverse
-- while type-checking the entire two-degree transport square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import LW.CohBase using (H)
open import Hopf.StableRecognition using (K)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelCountdown as Count
import Hopf.StableRecognitionBorelGradedWindow as Graded
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelInitialAtoms as Atoms
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelActualTermInitial as Term
import Hopf.StableRecognitionBorelOrdinaryCellTransport as Transport
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module G = Pages.At (typ B) (Path.At.Fiber B) D
    module PoolM = Pool.At m positive Q
    module P = Actual.At m positive Q 0 zero-≤
    module N = Named.At m positive Q
    module A = Atoms.At m positive Q
    module T = Term.At m positive Q
    module I = Insertion.On (K (suc m)) (K m)
    module O = Transport.On (K (suc m)) (K m)
      (λ p q → fst (G.page 0 p q)) (guard D) A.ordinary

  module Cell (p q : ℕ) (total : p + q ≤ guard D) where
    private
      module C = Graded.At 1 (Count.labels 1 PoolM.B.pool) p q
      module V = P.Cell p q total

    opaque
      formula : (b : C.C.Basis)
        → A.ordinary p q total (V.value b)
          ≡ I.insert p q
            (subst (λ d → H d (K m)) (V.q-position b)
              (A.fiber (N.actual 0 (fst b))))
            (subst (λ d → H d (K (suc m))) (V.p-position b)
              (A.base (N.actual 0 (fst b))))
      formula b = O.pure (V.p-position b) (V.q-position b)
        (V.expression-bound b) total
        (P.evaluate (N.actual 0 (fst b)) (V.expression-bound b))
        (A.fiber (N.actual 0 (fst b))) (A.base (N.actual 0 (fst b)))
        (T.formula (N.actual 0 (fst b)) (V.expression-bound b))
