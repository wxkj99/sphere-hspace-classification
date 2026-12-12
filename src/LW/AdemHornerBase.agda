{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemHornerBase where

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

open import LW.AdemHornerData public

Reps : (N : ℕ) (W : Type ℓ) → Type ℓ
Reps N W = (λ d → W → EM ℤ/2 d) ˣ N

repClasses : (N : ℕ) → Reps N W → Coeffsˣ N W
repClasses {W = W} N = mapˣ {A = λ d → W → EM ℤ/2 d} {B = λ d → H d W}
  (λ d (f : W → EM ℤ/2 d) → ∣ f ∣₂) N

elimCoeffs : (N : ℕ) (P : Coeffsˣ N W → Type ℓ')
  → ((c : Coeffsˣ N W) → isProp (P c))
  → ((r : Reps N W) → P (repClasses {W = W} N r))
  → (c : Coeffsˣ N W) → P c
elimCoeffs {W = W} zero P prop step = ST.elim {A = W → EM ℤ/2 zero}
  (λ c → isProp→isSet (prop c)) step
elimCoeffs {W = W} (suc N) P prop step (c , a) =
  elimCoeffs {W = W} N (λ c → (a : H (suc N) W) → P (c , a))
    (λ c → isPropΠ λ a → prop (c , a))
    (λ r → ST.elim {A = W → EM ℤ/2 (suc N)}
      (λ a → isProp→isSet (prop (repClasses {W = W} N r , a)))
      (λ f → step (r , f))) c a

raiseEM : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 n → EM ℤ/2 (suc n)
raiseEM zero = ⌣ₖ₂ {n = 1} {m = zero}
raiseEM (suc n) = ⌣ₖ₂ {n = 1} {m = suc n}

hornerEM : (N : ℕ) → Reps N W → RP × W → EM ℤ/2 N
hornerEM zero f xw = f (snd xw)
hornerEM {W = W} (suc N) (c , f) xw = raiseEM N (fst xw) (hornerEM {W = W} N c xw) +ₖ f (snd xw)

