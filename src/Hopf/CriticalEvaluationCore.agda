module Hopf.CriticalEvaluationCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (isEquiv; equiv-proof)
open import Cubical.Foundations.Pointed using (Pointed; _→∙_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; predℕ; doubleℕ)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ→Fin; isHomℤ→Fin)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (inducedFun-EM; EM→ΩEM+1; ΩEM+1→EM)
import Cubical.Cohomology.EilenbergMacLane.Base as EMH
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
open import Hopf.Algebra using (pow2; Op; Cycle; z)
import Hopf.LocalSquares as Local
open import Hopf.Dimensions using (pow2-positive; pow2-mono)
open import Hopf.DegreeLemmas using (loop-factor-degree; double-as-sum; critical-degree)

open import Hopf.PrimaryFiber public
import Hopf.SecondaryUniqueness as U
import Hopf.SecondaryExistence as Ext
import Hopf.LoopClassEvaluation as LoopEval

import Hopf.BarLinearity

bar : (j q m : ℕ) → Cycle j q → H (m + predℕ q) (ΩB j m)
bar j q m c = Hopf.BarLinearity.barL j q m (c .fst)

SecRep : (j q m : ℕ) → Cycle j q → Type
SecRep j q m c = Σ[ a ∈ H (m + predℕ q) (F j m) ] (restrict j m (m + predℕ q) a ≡ bar j q m c)

-- The null relation gives mere existence; exactness and the low ideal
-- lemma identify the underlying classes. The restriction equality is in a set.
opaque
  L : (j q m : ℕ) (c : Cycle j q) → 2 ≤ q → q ≤ pow2 (suc j) → q ≤ m → isContr (SecRep j q m c)
  L j q m c lo hi st = center , unique center
    where
    exists : PT.∥ SecRep j q m c ∥₁
    exists = Ext.CycleExtension.realize j q m c lo (bar j q m c)
      (LoopEval.loop-comparison j q m lo (c .fst))
    sameClass : (a b : SecRep j q m c) → a .fst ≡ b .fst
    sameClass a b = U.At.restriction-mono j m q lo hi st (a .fst) (b .fst) (a .snd ∙ sym (b .snd))
    unique : isProp (SecRep j q m c)
    unique a b = Σ≡Prop (λ _ → ST.squash₂ _ _) (sameClass a b)
    center : SecRep j q m c
    center = PT.rec unique (λ x → x) exists

φ : (i j m : ℕ) → i ≤ j → ¬ (j ≡ suc i) → pow2 i + pow2 j ≤ m
  → H (m + predℕ (pow2 i + pow2 j)) (F j m)
φ i j m ij gap st = L j (pow2 i + pow2 j) m (z i j ij gap)
  (≤-+-≤ (pow2-positive i) (pow2-positive j)) (≤-+-≤ (pow2-mono ij) ≤-refl) st .fst .fst

-- C, t = 1. Using the suspension count s₀ as parameter writes every
-- admissible m as s₀ + 2h and avoids subtracting a lower bound.
P : Type
P = EM ℤAbGroup 2

y : H 2 P
y = ST.∣ inducedFun-EM {G' = ℤAbGroup} {H' = ℤ/2} (ℤ→Fin 1 , isHomℤ→Fin 1) 2 ∣₂

yPow : (n : ℕ) → H (doubleℕ n) P
yPow zero = Cup.1ₕ {G'' = ℤ/2Ring}
yPow (suc n) = subst (λ d → H d P) (+'≡+ 2 (doubleℕ n))
  (Cup._⌣_ {G'' = ℤ/2Ring} {n = 2} {m = doubleℕ n} y (yPow n))

SuspP : ℕ → Type
SuspP zero = P
SuspP (suc n) = Susp (SuspP n)

baseP : (s₀ : ℕ) → SuspP s₀
baseP zero = 0ₖ {G = ℤAbGroup} 2
baseP (suc _) = north

suspendRep : {X : Type} (n : ℕ) → (X → K n) → Susp X → K (suc n)
suspendRep n f north = 0ₖ {G = ℤ/2} (suc n)
suspendRep n f south = 0ₖ {G = ℤ/2} (suc n)
suspendRep n f (merid x i) = EM→ΩEM+1 {G = ℤ/2} n (f x) i

σ : (s₀ n : ℕ) → H n P → H (s₀ + n) (SuspP s₀)
σ zero n a = a
σ (suc s₀) n a = ST.map (suspendRep (s₀ + n)) (σ s₀ n a)

module Critical (j s₀ : ℕ) (j≥2 : 2 ≤ j) where
  h = pow2 j
  m = s₀ + doubleℕ h
  gap : ¬ (j ≡ 1)
  gap eq₁ = <-irrefl (subst (2 ≤_) eq₁ j≥2)
  stable : pow2 0 + h ≤ m
  stable = ≤-trans (subst (suc h ≤_) (sym (double-as-sum h))
                       (≤-+-≤ (pow2-positive j) (≤-refl {m = h}))) ≤SumRight
  output-degree : s₀ + doubleℕ (h + pow2 (predℕ j)) ≡ m + h
  output-degree = critical-degree j s₀ (≤-trans ≤-sucℕ j≥2)

  input : H m (SuspP s₀)
  input = σ s₀ (doubleℕ h) (yPow h)

  output : H (m + h) (SuspP s₀)
  output = subst (λ d → H d (SuspP s₀)) output-degree
    (σ s₀ (doubleℕ (h + pow2 (predℕ j))) (yPow (h + pow2 (predℕ j))))

  operation : H (m + h) (F j m)
  operation = φ 0 j m zero-≤ gap stable

  CriticalValue : Type
  CriticalValue = (g : SuspP s₀ → F j m) → g (baseP s₀) ≡ f₀ j m → pull m g (u j m) ≡ input
                → pull (m + h) g (φ 0 j m zero-≤ gap stable) ≡ output

open Critical public using (CriticalValue)
