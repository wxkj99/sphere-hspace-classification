{-# OPTIONS --safe #-}
module Topology where

open import Basics public
open import Cubical.Foundations.Equiv public
open import Cubical.Foundations.Isomorphism public
open import Cubical.Foundations.HLevels public
open import Cubical.Foundations.Pointed public using (Pointed; Pointed₀; typ; pt; _→∙_)
open import Cubical.HITs.Susp.Base public using (Susp; north; south; merid; suspFun; suspFun↑)
open import Cubical.Homotopy.Connected public
open import Cubical.Algebra.AbGroup.Instances.IntMod public using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod public using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base public
  using (EM; EM∙; EM-raw∙; EM-raw; 0ₖ; hLevelEM)
open import Cubical.Homotopy.EilenbergMacLane.Properties public using
  (isConnectedEM; isHomogeneousEM; Iso-EM-ΩEM+1; EM→ΩEM+1; EM→ΩEM+1-0ₖ; ΩEM+1→EM-gen)
import Cubical.HITs.SetTruncation
import Cubical.HITs.PropositionalTruncation
module ST = Cubical.HITs.SetTruncation
module PT = Cubical.HITs.PropositionalTruncation
