{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedIndices where

-- Exact index accounting for the all-Nat derived-page engine. The
-- internal even offset is deliberately larger than the finite collar;
-- no negative homotopy degree or truncated subtraction is used.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver

triangle : ℕ → ℕ
triangle zero = zero
triangle (suc s) = suc s + triangle s

before : ℕ → ℕ
before zero = zero
before (suc s) = s + before s

triangle-before : (s : ℕ) → triangle s ≡ s + before s
triangle-before zero = refl
triangle-before (suc s) = cong (suc s +_) (triangle-before s)

before-successor : (s : ℕ) → before (suc s) ≡ triangle s
before-successor s = sym (triangle-before s)

private
  twice-step : (s t : ℕ) → 2 · (suc s + t) ≡ 2 · t + 2 · suc s
  twice-step s t = solveℕ!

  twice-end : (s : ℕ) → s · suc s + 2 · suc s ≡ suc s · suc (suc s)
  twice-end s = solveℕ!

  shuffle : (s a t : ℕ) → (s + a) + t ≡ a + (s + t)
  shuffle s a t = solveℕ!

  square-room : (s : ℕ) → s + (suc s + s · s) ≡ suc s · suc s
  square-room s = solveℕ!

triangle-formula : (s : ℕ) → 2 · triangle s ≡ s · suc s
triangle-formula zero = refl
triangle-formula (suc s) =
    twice-step s (triangle s)
  ∙ cong (λ x → x + 2 · suc s) (triangle-formula s)
  ∙ twice-end s

before-formula : (s : ℕ) → 2 · before (suc s) ≡ s · suc s
before-formula s = cong (2 ·_) (before-successor s) ∙ triangle-formula s

-- These are exactly the arguments visited by recursively exposing the
-- target or source of the actual image module D_s(a,k).
target-stage source-stage : (s a : ℕ) → ℕ
target-stage zero a = a
target-stage (suc s) a = target-stage s (s + a)
source-stage zero a = a
source-stage (suc s) a = source-stage s (suc (s + a))

homotopy-index : (s k : ℕ) → ℕ
homotopy-index zero k = k
homotopy-index (suc s) k = homotopy-index s (suc k)

target-stage-formula : (s a : ℕ) → target-stage s a ≡ a + before s
target-stage-formula zero a = sym (+-zero a)
target-stage-formula (suc s) a = target-stage-formula s (s + a) ∙ shuffle s a (before s)

source-stage-formula : (s a : ℕ) → source-stage s a ≡ a + triangle s
source-stage-formula zero a = sym (+-zero a)
source-stage-formula (suc s) a = source-stage-formula s (suc (s + a)) ∙ shuffle (suc s) a (triangle s)

homotopy-index-formula : (s k : ℕ) → homotopy-index s k ≡ k + s
homotopy-index-formula zero k = sym (+-zero k)
homotopy-index-formula (suc s) k = homotopy-index-formula s (suc k) ∙ sym (+-suc k s)

triangle-square : (s : ℕ) → triangle s ≤ s · s
triangle-square zero = ≤-refl
triangle-square (suc s) = ≤-trans (≤-+ˡ (triangle-square s)) (s , square-room s)

guard : ℕ → ℕ
guard D = 2 + D

offset : ℕ → ℕ
offset D = 2 · ((4 + D) · (4 + D))

private
  stage-room : (D : ℕ) → (D · D + 11 · D + 26)
    + ((2 + D) · (2 + D) + (2 + D)) ≡ 2 · ((4 + D) · (4 + D))
  stage-room D = solveℕ!

  degree-room : (D : ℕ) → (2 · (D · D) + 14 · D + 25)
    + ((2 + D) + ((2 + D) + 3)) ≡ 2 · ((4 + D) · (4 + D))
  degree-room D = solveℕ!

stage-bound : (D s q : ℕ) → s ≤ guard D → q ≤ guard D
  → triangle s + q ≤ offset D
stage-bound D s q pages height = ≤-trans
  (≤-+-≤ (≤-trans (triangle-square s) (≤-trans (≤-·ʳ {k = s} pages) (≤-·ˡ {k = guard D} pages))) height)
  (D · D + 11 · D + 26 , stage-room D)

degree-bound : (D s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
  → s + (p + q + 3) ≤ offset D
degree-bound D s p q pages total = ≤-trans
  (≤-+-≤ pages (≤-+ʳ total))
  (2 · (D · D) + 14 · D + 25 , degree-room D)

record Coordinates (M s p q : ℕ) : Type where
  field
    a k : ℕ
    stage : (a + triangle s) + q ≡ M
    degree : (k + s) + (p + q + 3) ≡ M

finite-coordinates : (D s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
  → Coordinates (offset D) s p q
finite-coordinates D s p q pages total .Coordinates.a = fst
  (stage-bound D s q pages (≤-+-transˡ total))
finite-coordinates D s p q pages total .Coordinates.k = fst
  (degree-bound D s p q pages total)
finite-coordinates D s p q pages total .Coordinates.stage =
  sym (+-assoc (fst (stage-bound D s q pages (≤-+-transˡ total))) (triangle s) q) ∙ snd (stage-bound D s q pages (≤-+-transˡ total))
finite-coordinates D s p q pages total .Coordinates.degree =
  sym (+-assoc (fst (degree-bound D s p q pages total)) s (p + q + 3)) ∙ snd (degree-bound D s p q pages total)

-- The actual homotopy group used by the initial LES is pi_(index+2).
-- This proof applies to every recursive source and target, independently
-- of the particular chosen finite-coordinate witnesses.
abelian-range : (s k : ℕ) → 2 ≤ suc (suc (homotopy-index s k))
abelian-range s k = suc-≤-suc (suc-≤-suc zero-≤)

-- Physical relative degree = M-(p+q); the LES group has one fewer
-- loop. Both statements retain the exact selected coordinates.
private
  relative-shuffle : (k s p q : ℕ)
    → suc (suc (suc (k + s))) + (p + q) ≡ (k + s) + (p + q + 3)
  relative-shuffle k s p q = solveℕ!

relative-degree : ∀ {M s p q} (c : Coordinates M s p q)
  → (suc (suc (suc (homotopy-index s (Coordinates.k c))))) + (p + q) ≡ M
relative-degree {s = s} {p} {q} c =
  cong (λ x → suc (suc (suc x)) + (p + q)) (homotopy-index-formula s (Coordinates.k c))
  ∙ relative-shuffle (Coordinates.k c) s p q ∙ Coordinates.degree c
