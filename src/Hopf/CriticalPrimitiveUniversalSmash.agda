{-# OPTIONS --safe --lossy-unification #-}
module Hopf.CriticalPrimitiveUniversalSmash where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
import Hopf.CriticalPrimitiveK2Rank as Bottom
import Hopf.CriticalPrimitiveLowestCup as Cup

module At (b : EM ℤ/2 3) where
  open Bottom.Based b public using (G; L; α; x; connected; bottom-rank; bottom-nonzero)
  module C = Cup.At G G connected connected α α bottom-rank bottom-rank bottom-nonzero
  open C public using (generator-map; generator; external; restriction; rank)
