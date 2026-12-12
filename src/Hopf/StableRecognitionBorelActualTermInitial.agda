{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelActualTermInitial where

-- Initial ordinary value of the SAME actual PageEvaluation evaluator,
-- on every ordered term in the finite collar.  All atom and product
-- inputs are supplied by their original geometric constructions.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Hopf.StableRecognition using (K)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionDerivedFinitePages as Pages
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelNamedTerms as Named
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelActualPageEvaluation as Actual
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelInitialAtoms as Atoms
import Hopf.StableRecognitionBorelPathInitialPure as Product
import Hopf.StableRecognitionBorelTermInitialPure as Induction
import Hopf.StableRecognitionBorelPureInsertionCalculus as Insertion

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    D = suc Q
    B = EM∙ ℤ/2 (suc m)
    module A = Pool.At m positive Q
    module T = Named.At m positive Q
    module G = Pages.At (typ B) (Path.At.Fiber B) D
    module E = Evaluation.At m positive Q 0 zero-≤
    module P = Actual.At m positive Q 0 zero-≤
    module U = Units.At m positive D
    module C = Atoms.At m positive Q
    module I = Insertion.On (K (suc m)) (K m)

    product-formula : (p q s r : ℕ) (total : (p + s) + (q + r) ≤ guard D)
      (left : p + q ≤ guard D) (right : s + r ≤ guard D)
      (a : fst (G.page 0 p q)) (b : fst (G.page 0 s r))
      (c : Cohomology.coHom q ℤ/2 (K m)) (d : Cohomology.coHom r ℤ/2 (K m))
      (u : Cohomology.coHom p ℤ/2 (K (suc m))) (v : Cohomology.coHom s ℤ/2 (K (suc m)))
      → C.ordinary p q left a ≡ I.insert p q c u
      → C.ordinary s r right b ≡ I.insert s r d v
      → C.ordinary (p + s) (q + r) total (Bilinear.value (P.products p q s r total) a b)
        ≡ I.insert (p + s) (q + r) (I.fiber-cup q r c d) (I.base-cup p s u v)
    product-formula p q s r total left right a b c d u v lp rp =
      F.formula c d a b u v
        (C.bound-independent p q F.left-bound left a ∙ lp)
        (C.bound-independent s r F.right-bound right b ∙ rp)
      where
      module F = Product.At m positive D p q s r total

    module Pure = Induction.On A.Index A.fiber-weight (K (suc m)) (K m) C.x-class C.y-class
    module Proof = Pure.WithEvaluation (λ p q → fst (G.page 0 p q)) (guard D)
      (U.unit 0 zero-≤) E.x-value E.y-value
      (λ p q s r total → Bilinear.value (P.products p q s r total))
      C.ordinary C.unit-value C.x-value C.y-value product-formula

  opaque
    formula : (t : T.T.Term) (bound : T.T.p t + T.T.q t ≤ guard D)
      → C.ordinary (T.T.p t) (T.T.q t) bound (P.evaluate t bound) ≡ C.inserted t
    formula = Proof.formula
