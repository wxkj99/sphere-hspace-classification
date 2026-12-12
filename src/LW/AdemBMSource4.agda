{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSource4 where

open import Cubical.Foundations.Prelude
open import LW.CohBase using (H)
open import LW.AdemBMSourceAt public
open import LW.AdemBMSourceStep using (Previous ; previous ; module Step)
import LW.AdemBMSource3 as Prev

module Sources {ℓ : Level} {W : Type ℓ}
  (c0 : H 6 W) (c1 : H 7 W) (c2 : H 8 W) (c3 : H 9 W)
  (c4 : H 10 W) (c5 : H 11 W) (c6 : H 12 W) where
  private
    module P = Prev.Sources {ℓ = ℓ} {W = W} c0 c1 c2 c3 c4 c5 c6
  open Step {W = W} 3 (previous P.sourceVec3 P.source3 P.sourcePath3) c4 public
    renaming (sourceVec to sourceVec4 ; sourceView to sourceView4 ; source to source4
             ; sourcePath to sourcePath4 ; sourceUnfold to sourceUnfold4 ; vectorUnfold to vectorUnfold4)
