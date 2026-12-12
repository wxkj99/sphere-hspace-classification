{-# OPTIONS --safe #-}
module Hopf.StableRecognitionFiniteComparisonBounds where

-- Page offset s denotes the differential d_(s+2). Bounds use addition,
-- never truncated subtraction. This proves that the finite comparison
-- visits only fibre heights < D, even at the last total degree D.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver

IsoRegion : (D k s p q : ℕ) → Type
IsoRegion D k s p q = (p + q < D) × (p + suc s ≤ k)

MonoRegion : (D k s p q : ℕ) → Type
MonoRegion D k s p q = (p + q ≤ D) × ((q < D) × (p ≤ k))

iso→mono : ∀ {D k s p q} → IsoRegion D k s p q → MonoRegion D k s p q
iso→mono (total , column) = <-weaken total ,
  (<-+-transˡ total , ≤-+-transʳ column)

previous-iso : ∀ {D k s p q} → IsoRegion D k (suc s) p q → IsoRegion D k s p q
previous-iso (total , column) = total , ≤-trans (≤-+ˡ ≤-sucℕ) column

incoming-total : ∀ a s q
  → suc (a + (q + suc s)) ≡ (a + suc (suc s)) + q
incoming-total a s q = solveℕ!

outgoing-total : ∀ p s b
  → (p + suc (suc s)) + b ≡ suc (p + (b + suc s))
outgoing-total p s b = solveℕ!

incoming-iso : ∀ {D k s a q}
  → MonoRegion D k s (a + suc (suc s)) q
  → IsoRegion D k s a (q + suc s)
incoming-iso {D} {s = s} {a} {q} (total , height , column) =
  subst (_≤ D) (sym (incoming-total a s q)) total ,
  ≤-trans (≤-+ˡ ≤-sucℕ) column

outgoing-mono : ∀ {D k s p b}
  → IsoRegion D k (suc s) p (b + suc s)
  → MonoRegion D k s (p + suc (suc s)) b
outgoing-mono {D} {s = s} {p} {b} (total , column) =
  subst (_≤ D) (sym (outgoing-total p s b)) total ,
  (≤<-trans (≤SumLeft {n = b} {k = suc s})
    (<-+-transˡ {k = p} {m = b + suc s} total) , column)

bottom-source : ∀ {D k s a}
  → a + suc (suc s) ≡ suc k → suc k ≤ D
  → IsoRegion D k s a (suc s)
bottom-source {D} {k} {s} {a} position bound =
  subst (_≤ D) (sym degree) bound , ≤-reflexive (injSuc degree)
  where
  degree : suc (a + suc s) ≡ suc k
  degree = sym (+-suc a (suc s)) ∙ position

-- A uniform stable page for a total-degree-D triangle is d_(D+2).
-- Both possible neighbours of a cell then lie outside the first quadrant.
stable-left : ∀ {D p q} → p + q ≤ D → p < suc (suc D)
stable-left total = ≤<-trans (≤-+-transʳ total) (<-weaken (suc-≤-suc <-suc))

stable-down : ∀ {D p q} → p + q ≤ D → q < suc D
stable-down total = ≤<-trans (≤-+-transˡ total) <-suc
