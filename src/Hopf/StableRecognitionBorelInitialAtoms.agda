{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelInitialAtoms where

-- Initial ordinary coordinates of the unit and every ACTUAL named
-- X/Y survivor used by PageEvaluation.  The original theta maps and
-- their exact dyadic/higher classes are retained.  Bounds are changed
-- only through the proposition expressing the same finite range.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Hopf.StableRecognition using (K; generator)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionTransgressionPower as Powers
import Hopf.StableRecognitionBorelActualPool as Pool
import Hopf.StableRecognitionBorelActualWords as Words
import Hopf.StableRecognitionBorelWordNormalization as Normal
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelPageEvaluation as Evaluation
import Hopf.StableRecognitionBorelUnitSurvivors as Units
import Hopf.StableRecognitionBorelUniversalPositive as Universal
import Hopf.StableRecognitionBorelUniversalUnits as UniversalUnits
import Hopf.StableRecognitionBorelTermCohomology as Classes

module At (m : ℕ) (positive : 0 < m) (Q : ℕ) where
  private
    D = suc Q
    module A = Pool.At m positive Q
    module W = Words.At m positive Q
    module E = Evaluation.At m positive Q 0 zero-≤
    module U = Units.At m positive D

  x-class : (a : A.Index) → Cohomology.coHom (A.fiber-weight a) ℤ/2 (K m)
  x-class a = Powers.Powers.dyadic (K m) (fst (fst (A.dyadic-index a))) _
    (generator (snd (fst (A.dyadic-index a))))

  y-class : (a : A.Index) → Cohomology.coHom (suc (A.fiber-weight a)) ℤ/2 (K (suc m))
  y-class a = Powers.Successor.higher-class m positive
    (fst (fst (A.dyadic-index a))) (snd (fst (A.dyadic-index a)))

  private
    module C = Classes.On A.Index A.fiber-weight (K (suc m)) (K m) x-class y-class
    module T = C.T

  open C public using (base-unit; fiber-unit; base; fiber; inserted;
    base-one; fiber-one; base-tensor; fiber-tensor; base-power; fiber-power;
    base-factor; fiber-factor; exponent; fiber-factor-value)

  ordinary : (p q : ℕ) (bound : p + q ≤ guard D)
    → fst (First.PathFibration.P.page m positive D p q bound 0 p q)
    → Cohomology.coHom p (Cohomology.coHomGr q ℤ/2 (K m)) (K (suc m))
  ordinary p q bound = Iso.fun (fst (First.PathFibration.ordinary m positive D p q bound))

  bound-independent : (p q : ℕ) (left right : p + q ≤ guard D) (z : _)
    → ordinary p q left z ≡ ordinary p q right z
  bound-independent p q left right z = cong (λ b → ordinary p q b z) (isProp≤ left right)

  opaque
    unit-value : (bound : 0 ≤ guard D)
      → ordinary 0 0 bound (U.unit 0 zero-≤) ≡ inserted T.one
    unit-value bound = bound-independent 0 0 bound zero-≤ U.initial
      ∙ U.initial-normalization ∙ sym (C.constant-insertion 0 fiber-unit)

    x-value : (due : Bool) (a : A.Index) (bound : A.fiber-weight a ≤ guard D)
      → ordinary 0 (A.fiber-weight a) bound (E.x-value a) ≡ inserted (T.X due a)
    x-value due a bound = cong (ordinary 0 (A.fiber-weight a) bound)
        (E.x-active a zero-≤
          ∙ cong (W.Factor.source-family a 0) (isProp≤ _ zero-≤))
      ∙ bound-independent 0 (A.fiber-weight a) bound
          (Universal.source-total (A.fiber-weight a) D (snd (A.dyadic-index a))) _
      ∙ W.Factor.source-dyadic a ∙ sym (C.constant-insertion (A.fiber-weight a) (x-class a))

    y-value : (a : A.Index) (bound : suc (A.fiber-weight a) + 0 ≤ guard D)
      → ordinary (suc (A.fiber-weight a)) 0 bound (E.y-value a) ≡ inserted (T.Y a)
    y-value a bound = cong (ordinary (suc (A.fiber-weight a)) 0 bound)
        (E.y-active a zero-≤
          ∙ cong (W.Factor.target-family a 0) (isProp≤ _ zero-≤))
      ∙ bound-independent (suc (A.fiber-weight a)) 0 bound
          (UniversalUnits.target-total (A.fiber-weight a) D (snd (A.dyadic-index a))) _
      ∙ Normal.At.target-unit-normalization m positive
          (fst (fst (A.dyadic-index a))) (snd (fst (A.dyadic-index a))) D (snd (A.dyadic-index a))
      ∙ C.unit-insertion (suc (A.fiber-weight a)) (y-class a)
