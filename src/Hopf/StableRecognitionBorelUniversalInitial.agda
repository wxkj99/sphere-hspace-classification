{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelUniversalInitial where

-- Actual geometric E2 data for K_(N-1) -> P K_N -> K_N, N >= 2.
-- Every coefficient group is the genuine cohomology group.  Only the
-- geometric low-degree calculation is used; no recognition hypothesis
-- or polynomial generation enters this module.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupIso; invGroupIso; GroupIso→GroupEquiv)
open import Cubical.Algebra.Module using (LeftModule→Group)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionDerivedIndices
import Hopf.StableRecognitionDerivedFinitePages as Finite
import Hopf.StableRecognitionPathFibration as Path
import Hopf.StableRecognitionBorelFirstPage as First
import Hopf.StableRecognitionBorelPageVanishing as Vanishing
import Hopf.StableRecognitionBorelEMLowDegree as Low
import Hopf.StableRecognitionBorelEMPositive as Fundamental
import Hopf.StableRecognitionFiniteCoefficientCoordinates as Coefficient
import Hopf.StableRecognitionBorelNamedCoordinates as Named

module InWindow (n D : ℕ) (degree-bound : suc (suc n) ≤ D) where
  m : ℕ
  m = suc n

  N : ℕ
  N = suc m

  m-positive : 0 < m
  m-positive = suc-≤-suc zero-≤

  N-positive : 0 < N
  N-positive = suc-≤-suc zero-≤

  B : Pointed₀
  B = EM∙ ℤ/2 N

  module F = Path.At B
  module P = Finite.At (typ B) F.Fiber D
  module V = Vanishing.At (typ B) F.Fiber D

  source-total : 0 + m ≤ guard D
  source-total = ≤-suc (≤-suc (≤-trans ≤-sucℕ degree-bound))

  target-total : N + 0 ≤ guard D
  target-total = subst (_≤ guard D) (sym (+-zero N)) (≤-suc (≤-suc degree-bound))

  strip-zero : (s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
    → 0 < p → p < N → isContr (fst (P.page s p q))
  strip-zero s p q pages total positive below = V.from-initial s p q pages total
    (isOfHLevelRetractFromIso 0 (fst I.ordinary) C.contractible)
    where
    module I = First.PathFibration m m-positive D p q total
    module C = Low.Positive N p positive below (E.coHomGr q ℤ/2 (Low.K m))

  module Source = First.PathFibration m m-positive D 0 m source-total
  module SourceUnit = Low.Zero N N-positive (E.coHomGr m ℤ/2 (Low.K m))

  module SourceNamed = Named.Through
    {A = LeftModule→Group (P.page 0 0 m)}
    {B = AbGroup→Group (E.coHomGr 0 (E.coHomGr m ℤ/2 (Low.K m)) (typ B))}
    {C = AbGroup→Group (E.coHomGr m ℤ/2 (Low.K m))} {D = AbGroup→Group ℤ/2}
    Source.ordinary (invGroupIso SourceUnit.unit-group-iso)
    (Fundamental.coordinates m m-positive) (Fundamental.fundamental m)

  source-initial-coordinates : GroupIso (LeftModule→Group (P.page 0 0 m)) (AbGroup→Group ℤ/2)
  source-initial-coordinates = SourceNamed.coordinates

  source-initial-class : fst (P.page 0 0 m)
  source-initial-class = SourceNamed.point

  source-initial-one : Iso.fun (fst source-initial-coordinates) source-initial-class ≡ one2
  source-initial-one = SourceNamed.point-value ∙ Fundamental.fundamental-one m m-positive

  source-initial-formula : Iso.fun (fst Source.ordinary) source-initial-class
    ≡ Iso.fun SourceUnit.unit-iso (Fundamental.fundamental m)
  source-initial-formula = SourceNamed.point-ordinary

  module Target = First.PathFibration m m-positive D N 0 target-total
  module FiberUnit = Low.Zero m m-positive ℤ/2
  module Normalize = Coefficient.Change (typ B) N
    (E.coHomGr 0 ℤ/2 (Low.K m)) ℤ/2
    (GroupIso→GroupEquiv (invGroupIso FiberUnit.unit-group-iso))

  module TargetNamed = Named.Through
    {A = LeftModule→Group (P.page 0 N 0)}
    {B = AbGroup→Group (E.coHomGr N (E.coHomGr 0 ℤ/2 (Low.K m)) (typ B))}
    {C = AbGroup→Group (E.coHomGr N ℤ/2 (typ B))} {D = AbGroup→Group ℤ/2}
    Target.ordinary Normalize.changeGroupIso
    (Fundamental.coordinates N N-positive) (Fundamental.fundamental N)

  target-initial-coordinates : GroupIso (LeftModule→Group (P.page 0 N 0)) (AbGroup→Group ℤ/2)
  target-initial-coordinates = TargetNamed.coordinates

  target-initial-class : fst (P.page 0 N 0)
  target-initial-class = TargetNamed.point

  target-initial-one : Iso.fun (fst target-initial-coordinates) target-initial-class ≡ one2
  target-initial-one = TargetNamed.point-value ∙ Fundamental.fundamental-one N N-positive

  target-initial-formula : Iso.fun (fst Target.ordinary) target-initial-class
    ≡ Iso.inv Normalize.changeIso (Fundamental.fundamental N)
  target-initial-formula = TargetNamed.point-ordinary

-- The smallest window is obtained by D = suc (suc n), degree-bound = ≤-refl.
