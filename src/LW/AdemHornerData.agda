{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemHornerData where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using
  (RP→EM-ℤ/2-CharacIso ; +'-suc₁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohFinite
open import LW.CohKunneth
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂)
open import LW.AdemAlgebra
open PlusBis

private
  variable
    ℓ ℓ' : Level
    W : Type ℓ

RP : Type
RP = EM ℤ/2 1

uH : {W : Type ℓ} → H 1 (RP × W)
uH {W = W} = ∣ (λ (z : RP × W) → fst z) ∣₂

zeros : (N : ℕ) → Coeffsˣ N W
zeros {W = W} zero = 0ₕ zero {G = ℤ/2} {A = W}
zeros {W = W} (suc N) = zeros {W = W} N , 0ₕ (suc N) {G = ℤ/2} {A = W}

plusCoeffs : (N : ℕ) → Coeffsˣ N W → Coeffsˣ N W → Coeffsˣ N W
plusCoeffs {W = W} zero = _+ₕ_ {n = zero} {G = ℤ/2} {A = W}
plusCoeffs {W = W} (suc N) (a , x) (b , y) = plusCoeffs {W = W} N a b , _+ₕ_ {n = suc N} {G = ℤ/2} {A = W} x y

-- Degree-indexed Horner form, with the coefficient of u^0 last.
eval : (N : ℕ) → Coeffsˣ N W → H N (RP × W)
eval {W = W} zero c = pullH {Z = W} {W = RP × W} zero snd c
eval {W = W} (suc N) (c , a) = _+ₕ_ {n = suc N} {G = ℤ/2} {A = RP × W}
  (raise N (uH {W = W}) (eval {W = W} N c))
  (pullH {Z = W} {W = RP × W} (suc N) snd a)

