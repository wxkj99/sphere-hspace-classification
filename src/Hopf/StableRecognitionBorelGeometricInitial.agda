{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelGeometricInitial where

-- Phi_2 now lands in the actual selected geometric E2 page.  The
-- ordinary-cohomology coordinate map is the genuine EM coefficient
-- map already identified in BorelFirstPage, and its inverse is used
-- on the original integer module, whose scalar structure is retained.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Module
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Bott.Algebra.LinearMapOperations using (zeroHom)
open import Hopf.StableRecognition using (χ; classOf)
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionWindowCoordinates using (linear-equivalence)
open import Hopf.StableRecognitionDerivedIndices using (guard)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionFiniteComparisonGrid as Grid
import Hopf.StableRecognitionFiniteComparisonBounded as Bounded
import Hopf.StableRecognitionBorelInitialGrid as Initial
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelIntegralHom as IntegralHom
import Hopf.StableRecognitionBorelActualBasis as ActualBasis
import Hopf.StableRecognitionBorelInitialConjugation as Conjugation

module At (m : ℕ) (positive : 0 < m) (Q : ℕ)
  (recognized : (q : ℕ) → q ≤ Q → isEquiv (χ m q)) where
  module I = Initial.At m positive Q recognized

  D : ℕ
  D = suc Q

  Base : Pointed₀
  Base = EM∙ ℤ/2 (suc m)

  module F = Path.At Base
  module P = Finite.At (typ Base) F.Fiber D

  opaque
    ordinary : (p q : ℕ) → p + q ≤ guard D → LinearIso (P.page 0 p q) (I.target p q)
    ordinary p q total = IntegralHom.coordinates {A = P.page 0 p q} {B = I.target p q}
      (First.PathFibration.ordinary m positive D p q total)

    ordinary-formula : (p q : ℕ) (total : p + q ≤ guard D) (v : fst (P.page 0 p q))
      → fst (LinearIso.forward (ordinary p q total)) v
        ≡ Iso.fun (fst (First.PathFibration.ordinary m positive D p q total)) v
    ordinary-formula p q total v = refl

  module Transport = Conjugation.Over.At Integral.ℤRing D (guard D) (≤-suc (≤-suc ≤-refl))
    I.comparison (P.page 0) I.initial-coordinates I.zero-equivalence ordinary

  open Transport public using (map; map-bounded; ordinary-map; comparison; initial-coordinates; zero-equivalence)

-- Actual class formulas and the specified chi triangle are in
-- StableRecognitionBorelGeometricEvaluation, which consumes this same map.
