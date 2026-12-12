{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSource5 where

open import Cubical.Foundations.Prelude
open import LW.CohBase using (H)
open import LW.AdemBMSourceAt public
open import LW.AdemBMSourceStep using (Previous ; previous ; module Step)
import LW.AdemBMSource4 as Prev

module Sources {ℓ : Level} {W : Type ℓ}
  (c0 : H 6 W) (c1 : H 7 W) (c2 : H 8 W) (c3 : H 9 W)
  (c4 : H 10 W) (c5 : H 11 W) (c6 : H 12 W) where
  private
    module P = Prev.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6
  open Step {W = W} 4 (previous P.sourceVec4 P.source4 P.sourcePath4) c5 public
    renaming (sourceVec to sourceVec5 ; sourceView to sourceView5 ; source to source5
             ; sourcePath to sourcePath5 ; sourceUnfold to sourceUnfold5 ; vectorUnfold to vectorUnfold5)
