{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSources where
open import Cubical.Foundations.Prelude
open import LW.CohBase using (H)
open import LW.AdemBMSourceAt public
import LW.AdemBMSource0 as S0
import LW.AdemBMSource1 as S1
import LW.AdemBMSource2 as S2
import LW.AdemBMSource3 as S3
import LW.AdemBMSource4 as S4
import LW.AdemBMSource5 as S5
import LW.AdemBMSource6 as S6

module Sources {ℓ : Level} {W : Type ℓ}
  (c0 : H 6 W)
  (c1 : H 7 W)
  (c2 : H 8 W)
  (c3 : H 9 W)
  (c4 : H 10 W)
  (c5 : H 11 W)
  (c6 : H 12 W)
  where
  open S0.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source0 ; sourceUnfold0)
  open S1.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source1 ; sourceUnfold1)
  open S2.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source2 ; sourceUnfold2)
  open S3.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source3 ; sourceUnfold3)
  open S4.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source4 ; sourceUnfold4)
  open S5.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source5 ; sourceUnfold5)
  open S6.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6 public using (source6 ; sourceUnfold6 ; sourceVec6 ; sourcePath6)
