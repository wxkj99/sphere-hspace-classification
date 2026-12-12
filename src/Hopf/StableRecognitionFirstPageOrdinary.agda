{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionFirstPageOrdinary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupIso)
open import Cubical.Homotopy.Group.Base using (πGr)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionLocalTrivialization as Trivialization

-- The group in the coefficient slot is the actual cohomology of the
-- specified base fiber.  Finite-dimensional coordinates are not assumed
-- in obtaining this first-page comparison.
module At (B : Pointed₀) (F : typ B → Type)
  (connected : isConnected 3 (typ B)) (j p q : ℕ) where
  module P = Layers.FirstPage (typ B) F j p q
  module T = Trivialization.Trivialize B connected P.L.Coefficient

  actual-first-page : GroupIso (πGr (suc j) P.L.ActualLayer)
    (AbGroup→Group (E.coHomGr p (E.coHomGr q ℤ/2 (F (pt B))) (typ B)))
  actual-first-page = compGroupIso P.actual-first-page-group (T.cohomology p)

