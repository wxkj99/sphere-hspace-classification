{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemMasterPointwise where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Compat using (EM₁-ℤ/2→RP∞')
open import LW.Steenrod.Base using (S ; ∑RP∞' ; ∑RP∞'const)
open import LW.Steenrod.MasterTheorem using (S-MasterTheorem ; ∑RP∞'Fubini)
open import LW.CohBase
open PlusBis

open import LW.AdemMasterRaw using (normalizedS-iterate)

opaque
  totalEM-iterate : (n : ℕ) (u v : EM ℤ/2 1) (y : EM ℤ/2 n)
    → totalEM (n +' n) u (totalEM n v y)
      ≡ totalEM (n +' n) v (totalEM n u y)
  totalEM-iterate n u v y = normalizedS-iterate
    (EM₁-ℤ/2→RP∞' u) (EM₁-ℤ/2→RP∞' v) n y

