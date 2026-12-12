{-# OPTIONS --safe --lossy-unification #-}
module LW.StablePolynomialBase where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf using
  (RP→EM-ℤ/2-CharacIso ; +'-suc₁)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.Steenrod.SumTemp2 using (⌣ₖ₂ ; projˣ ; lastˣ)
open import LW.CohBase
open import LW.CohFinite
open import LW.CohKunneth
open import LW.StableAlgebra
open PlusBis

private
  variable
    ℓ ℓ' : Level
    W : Type ℓ

RP : Type
RP = EM ℤ/2 1

u : {W : Type ℓ} → H 1 (RP × W)
u = ∣ fst ∣₂

eval : (N : ℕ) → Coeffsˣ N W → H N (RP × W)
eval zero c = pullH zero snd c
eval (suc N) (c , a) = raise N u (eval N c) +ₕ pullH (suc N) snd a

Reps : (N : ℕ) (W : Type ℓ) → Type ℓ
Reps N W = (λ d → W → EM ℤ/2 d) ˣ N

repClasses : (N : ℕ) → Reps N W → Coeffsˣ N W
repClasses {W = W} N = mapˣ {A = λ d → W → EM ℤ/2 d}
  {B = λ d → H d W} (λ d f → ∣ f ∣₂) N

elimCoeffs : (N : ℕ) (P : Coeffsˣ N W → Type ℓ')
  → ((c : Coeffsˣ N W) → isProp (P c))
  → ((r : Reps N W) → P (repClasses N r)) → (c : Coeffsˣ N W) → P c
elimCoeffs {W = W} zero P prop step = ST.elim
  (λ c → isProp→isSet (prop c)) step
elimCoeffs {W = W} (suc N) P prop step (c , a) =
  elimCoeffs N (λ c → (a : H (suc N) W) → P (c , a))
    (λ c → isPropΠ λ a → prop (c , a))
    (λ r → ST.elim (λ a → isProp→isSet (prop (repClasses N r , a)))
      (λ f → step (r , f))) c a

raiseEM : (n : ℕ) → EM ℤ/2 1 → EM ℤ/2 n → EM ℤ/2 (suc n)
raiseEM zero = ⌣ₖ₂ {n = 1} {m = zero}
raiseEM (suc n) = ⌣ₖ₂ {n = 1} {m = suc n}

rawEval : (N : ℕ) → Reps N W → RP × W → EM ℤ/2 N
rawEval zero f xw = f (snd xw)
rawEval (suc N) (c , f) xw = raiseEM N (fst xw) (rawEval N c xw) +ₖ f (snd xw)

opaque
  raiseEM-subst : (N : ℕ) (x : RP) (a : EM ℤ/2 N)
    → subst (EM ℤ/2) (+'-suc₁ N) (⌣ₖ₂ {n = 1} {m = N} x a) ≡ raiseEM N x a
  raiseEM-subst zero x a = transportRefl (raiseEM zero x a)
  raiseEM-subst (suc N) x a = transportRefl (raiseEM (suc N) x a)

  raise-rep : (N : ℕ) (f : W → RP) (g : W → EM ℤ/2 N)
    → raise N ∣ f ∣₂ ∣ g ∣₂ ≡ ∣ (λ w → raiseEM N (f w) (g w)) ∣₂
  raise-rep zero f g = refl
  raise-rep (suc N) f g = refl

  eval-rep : (N : ℕ) (r : Reps N W)
    → eval N (repClasses N r) ≡ ∣ rawEval N r ∣₂
  eval-rep zero f = refl
  eval-rep (suc N) (r , f) =
    cong (λ a → raise N u a +ₕ pullH (suc N) snd ∣ f ∣₂) (eval-rep N r)
    ∙ cong (_+ₕ pullH (suc N) snd ∣ f ∣₂) (raise-rep N fst (rawEval N r))

