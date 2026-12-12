{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSource0 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax ; 0ₕ ; rUnitₕ)
open import LW.CohBase
open import LW.CohKunneth using (Coeffsˣ)
open import LW.CohCartan using (T-Cartan ; Cartan-degree)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemFinite
open import LW.AdemParameters
open import LW.AdemExpansion
open import LW.AdemFinish
open PlusBis

open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.AdemBMInduction

open import LW.AdemBMSourceAt public

module Sources {ℓ : Level} {W : Type ℓ}
  (c0 : H 6 W)
  (c1 : H 7 W)
  (c2 : H 8 W)
  (c3 : H 9 W)
  (c4 : H 10 W)
  (c5 : H 11 W)
  (c6 : H 12 W)
  where

  sourceVec0 : Coeffsˣ 6 W
  sourceVec0 = constantCoeffs {W = W} 6 c0

  opaque
    vectorUnfold0 : sourceVec0 ≡ constantCoeffs {W = W} 6 c0
    vectorUnfold0 = refl

    sourceView0 : Σ[ y ∈ H 6 (RP × W) ] At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) 6 sourceVec0 ≡ y
    sourceView0 = At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) 6 sourceVec0 , refl

  source0 : H 6 (RP × W)
  source0 = fst sourceView0

  opaque
    sourcePath0 : At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) 6 sourceVec0 ≡ source0
    sourcePath0 = snd sourceView0

  opaque
    sourceUnfold0 : source0 ≡ pullH {Z = W} {W = RP × W} 6 snd c0
    sourceUnfold0 = sym sourcePath0
      ∙ᵒ map-path (At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) 6) vectorUnfold0
      ∙ᵒ At.evalAt-constant {W = W} {Z = RP × W} snd (uH {W = W}) 6 c0
