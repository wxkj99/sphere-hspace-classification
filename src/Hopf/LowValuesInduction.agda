module Hopf.LowValuesInduction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; doubleℕ; snotz; injSuc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.Data.Empty as Empty
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.CriticalEvaluationCore as S
open import Hopf.CycleModule using (Cycle)
open import Hopf.ActionLaws using (zeroH)
open import Hopf.Dimensions using (pow2)
open import Hopf.DegreeLemmas using (double-as-sum)
import Hopf.LowValues as L
import Hopf.LowValuesProduct as P

private
  data Parity : ℕ → Type where
    even : (t : ℕ) → Parity (doubleℕ t)
    odd : (t : ℕ) → Parity (suc (doubleℕ t))

  parity : (n : ℕ) → Parity n
  parity zero = even 0
  parity (suc n) with parity n
  ... | even t = odd t
  ... | odd t = even (suc t)

  unequal : ∀ a b → suc (doubleℕ a) ≡ doubleℕ b → Empty.⊥
  unequal _ zero p = snotz p
  unequal zero (suc b) p = snotz (sym (injSuc p))
  unequal (suc a) (suc b) p = unequal a b (injSuc (injSuc p))

-- Only even, strictly subcritical degrees at nonzero predecessor index.
-- The three independent geometric inputs mention neither V nor Theorem C.
module Even (j t : ℕ) (pos : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j)) where
  module T = L.Step j (doubleℕ t) pos short
  module R = P.Row j (doubleℕ t) pos short
  Restriction = (η : S.H T.n (S.F T.k T.b)) → T.Restriction η
  Independence = T.same-lift
  Expansion = (c : Cycle j T.q) → PT.∥ R.Expansion c ∥₁

Geometry : Type
Geometry = (j t : ℕ) → 1 ≤ j → (pos : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → Even.Restriction j t pos short × (Even.Independence j t pos short × Even.Expansion j t pos short)

-- Separate the arithmetic induction from the geometric construction
-- of its even step, so both restriction and direct descent can use it.
EvenStep : Type
EvenStep = ∀ j t → 1 ≤ j → (pos : 0 < doubleℕ t) (short : suc (doubleℕ t) < pow2 (suc j))
  → L.V j → (g : L.Lift (suc j) (L.m (suc j)) (S.yPow (pow2 (suc j))))
  → (η : S.H (L.m (suc j) + doubleℕ t) (S.F (suc j) (L.m (suc j))))
  → S.pull (L.m (suc j) + doubleℕ t) (g .fst) η ≡ zeroH (L.m (suc j) + doubleℕ t)

-- Genuine induction: a positive interior bidegree or a higher-coordinate
-- endpoint error is killed by exactly V_j inside Row.step.
inductStep : EvenStep → (k : ℕ) → L.V k
inductStep step zero g covers e pos small = Empty.rec (¬-<-zero (≤-trans pos (pred-≤-pred small)))
inductStep step 1 = L.base
inductStep step (suc (suc k)) g covers e pos small = by-parity (inductStep step (suc k)) e (parity e) pos small
  where
  j = suc k
  b = L.m (suc j)
  by-parity : L.V j → ∀ d → Parity d → 0 < d → d < pow2 (suc j) → (η : S.H (b + d) (S.F (suc j) b))
    → S.pull (b + d) g η ≡ zeroH (b + d)
  by-parity ih _ (odd t) pos small η = L.odd-value (suc j) t (S.pull (b + suc (doubleℕ t)) g η)
  by-parity ih _ (even t) pos small η = step j t zero-<suc pos short ih (g , covers) η
    where
    short = ≤→< small λ p → unequal t (pow2 j) (p ∙ sym (double-as-sum (pow2 j)))



induct : Geometry → (k : ℕ) → L.V k
induct geom = inductStep λ j t high pos short ih g η → P.Row.step j (doubleℕ t) pos short ih
  (geom j t high pos short .fst) (geom j t high pos short .snd .fst)
  (geom j t high pos short .snd .snd) g η
