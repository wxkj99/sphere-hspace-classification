{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMSourceAt where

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

open import LW.AdemBMSourceBase public

opaque
  eval-at : ∀ {ℓ} {W : Type ℓ} (n : ℕ) (c : Coeffsˣ n W)
    → eval {W = W} n c ≡ At.evalAt {W = W} {Z = RP × W} snd (uH {W = W}) n c
  eval-at zero c = refl
  eval-at {W = W} (suc n) (c , a) = cong
    (λ (h : H n (RP × W)) → _+ₕ_ {n = suc n} {G = ℤ/2} {A = RP × W}
      (raise {W = RP × W} n (uH {W = W}) h)
      (pullH {Z = W} {W = RP × W} (suc n) snd a))
    (eval-at {W = W} n c)

