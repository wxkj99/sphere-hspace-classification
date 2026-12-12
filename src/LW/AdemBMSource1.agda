{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSource1 where

open import Cubical.Foundations.Prelude
open import LW.CohBase using (H)
open import LW.AdemBMSourceAt public
open import LW.AdemBMSourceStep using (Previous ; previous ; module Step)
import LW.AdemBMSource0 as Prev

module Sources {ℓ : Level} {W : Type ℓ}
  (c0 : H 6 W) (c1 : H 7 W) (c2 : H 8 W) (c3 : H 9 W)
  (c4 : H 10 W) (c5 : H 11 W) (c6 : H 12 W) where
  private
    module P = Prev.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6
  open Step {W = W} 0 (previous P.sourceVec0 P.source0 P.sourcePath0) c1 public
    renaming (sourceVec to sourceVec1 ; sourceView to sourceView1 ; source to source1
             ; sourcePath to sourcePath1 ; sourceUnfold to sourceUnfold1 ; vectorUnfold to vectorUnfold1)
