{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemHornerRaw where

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

open import LW.AdemHornerBase public

private
  variable
    ℓ : Level
    W : Type ℓ

opaque
  raiseEM-subst : (n : ℕ) (u : EM ℤ/2 1) (a : EM ℤ/2 n)
    → subst (EM ℤ/2) (+'-suc₁ n) (⌣ₖ₂ {n = 1} {m = n} u a)
      ≡ raiseEM n u a
  raiseEM-subst zero u a = transportRefl (⌣ₖ₂ {n = 1} {m = zero} u a)
  raiseEM-subst (suc n) u a = transportRefl (⌣ₖ₂ {n = 1} {m = suc n} u a)

  raise-β : (n : ℕ) (u : W → EM ℤ/2 1) (f : W → EM ℤ/2 n)
    → raise n ∣ u ∣₂ ∣ f ∣₂ ≡ ∣ (λ w → raiseEM n (u w) (f w)) ∣₂
  raise-β zero u f = refl
  raise-β (suc n) u f = refl

opaque
  eval-raw : (N : ℕ) (r : Reps N W)
    → eval {W = W} N (repClasses {W = W} N r) ≡ ∣ hornerEM {W = W} N r ∣₂
  eval-raw zero r = refl
  eval-raw {W = W} (suc N) (r , f) =
    cong (λ (h : H N (RP × W)) → _+ₕ_ {n = suc N} {G = ℤ/2} {A = RP × W}
      (raise N (uH {W = W}) h) ∣ (λ (xw : RP × W) → f (snd xw)) ∣₂)
      (eval-raw {W = W} N r)
    ∙ cong (λ h → _+ₕ_ {n = suc N} {G = ℤ/2} {A = RP × W}
        h ∣ (λ (xw : RP × W) → f (snd xw)) ∣₂)
      (raise-β {W = RP × W} N fst (hornerEM {W = W} N r))

