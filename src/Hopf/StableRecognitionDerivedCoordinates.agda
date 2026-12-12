{-# OPTIONS --safe #-}
module Hopf.StableRecognitionDerivedCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Tactics.NatSolver
open import Hopf.StableRecognitionDerivedIndices

stage-index : (D s p q : ℕ) → ℕ
stage-index D s p q = offset D ∸ (triangle s + q)

loop-index : (D s p q : ℕ) → ℕ
loop-index D s p q = offset D ∸ (s + (p + q + 3))

-- Monus is used solely as a computable selector. The two exact additive
-- equations below are proved before any selected index is interpreted.
selected : (D s p q : ℕ) → s ≤ guard D → p + q ≤ guard D
  → Coordinates (offset D) s p q
selected D s p q pages total .Coordinates.a = stage-index D s p q
selected D s p q pages total .Coordinates.k = loop-index D s p q
selected D s p q pages total .Coordinates.stage =
  sym (+-assoc (stage-index D s p q) (triangle s) q)
  ∙ ≤-∸-+-cancel (stage-bound D s q pages (≤-+-transˡ total))
selected D s p q pages total .Coordinates.degree =
  sym (+-assoc (loop-index D s p q) s (p + q + 3))
  ∙ ≤-∸-+-cancel (degree-bound D s p q pages total)

a-unique : ∀ {M s p q} (c d : Coordinates M s p q) → Coordinates.a c ≡ Coordinates.a d
a-unique c d = inj-+m (inj-+m (Coordinates.stage c ∙ sym (Coordinates.stage d)))

k-unique : ∀ {M s p q} (c d : Coordinates M s p q) → Coordinates.k c ≡ Coordinates.k d
k-unique c d = inj-+m (inj-+m (Coordinates.degree c ∙ sym (Coordinates.degree d)))

private
  column-left : (a b s q : ℕ) → (a + b) + (s + q) ≡ (a + (s + b)) + q
  column-left a b s q = solveℕ!

  column-right : (k s p q : ℕ) → (k + s) + (p + q + 3) ≡ (k + p + 3) + (s + q)
  column-right k s p q = solveℕ!

  pi-shape : (k s : ℕ) → suc (suc (suc k + s)) ≡ k + s + 3
  pi-shape k s = solveℕ!

  high-shape : (d a t q : ℕ) → d + suc ((a + t) + q) ≡ suc ((d + q) + (a + t))
  high-shape d a t q = solveℕ!

  high-end : (s a t : ℕ) → suc (s + (a + t)) ≡ suc (s + a) + t
  high-end s a t = solveℕ!

-- The source of j_s lives in an image whose original target stage is
-- exactly k+p+3, not a truncated subtraction approximation.
target-column : ∀ {M s p q} (c : Coordinates M s p q)
  → target-stage s (Coordinates.a c) ≡ Coordinates.k c + p + 3
target-column {s = s} {p} {q} c = target-stage-formula s a ∙ inj-+m equality
  where
  a = Coordinates.a c
  k = Coordinates.k c
  equality : (a + before s) + (s + q) ≡ (k + p + 3) + (s + q)
  equality = column-left a (before s) s q
    ∙ cong (λ t → (a + t) + q) (sym (triangle-before s))
    ∙ Coordinates.stage c ∙ sym (Coordinates.degree c) ∙ column-right k s p q

j-pi : (s k : ℕ) → suc (suc (homotopy-index s (suc k))) ≡ k + s + 3
j-pi s k = cong (λ t → suc (suc t)) (homotopy-index-formula s (suc k)) ∙ pi-shape k s

j-source-low : ∀ {M s p q} (c : Coordinates M s p q) → p ≤ s
  → target-stage s (Coordinates.a c) ≤ suc (suc (homotopy-index s (suc (Coordinates.k c))))
j-source-low {s = s} c column = subst2 _≤_
  (sym (target-column c)) (sym (j-pi s (Coordinates.k c)))
  (≤-+ʳ {k = 3} (≤-+ˡ {k = Coordinates.k c} column))

j-source-degree : ∀ {M s p q} (c : Coordinates M s p q)
  → suc (suc (homotopy-index s (suc (Coordinates.k c)))) + (p + q) ≡ M
j-source-degree {s = s} {p} {q} c =
  cong (_+ (p + q)) (j-pi s (Coordinates.k c))
  ∙ arithmetic (Coordinates.k c) s p q ∙ Coordinates.degree c
  where
  arithmetic : ∀ k s p q → (k + s + 3) + (p + q) ≡ (k + s) + (p + q + 3)
  arithmetic k s p q = solveℕ!

k-target-high : ∀ {M s p q} (c : Coordinates M s p q) → q ≤ s
  → M < source-stage s (suc (s + Coordinates.a c))
k-target-high {s = s} {q = q} c (d , height) = d ,
    cong (λ m → d + suc m) (sym (Coordinates.stage c))
  ∙ high-shape d a (triangle s) q
  ∙ cong (λ t → suc (t + (a + triangle s))) height
  ∙ high-end s a (triangle s)
  ∙ sym (source-stage-formula s (suc (s + a)))
  where
  a = Coordinates.a c

private
  center-stage : ∀ h a t q → (h + a + t) + q ≡ (a + (h + t)) + q
  center-stage h a t q = solveℕ!

center : ∀ {M s p q} → Coordinates M (suc s) p q → Coordinates M s p q
center {s = s} c .Coordinates.a = suc (s + Coordinates.a c)
center c .Coordinates.k = suc (Coordinates.k c)
center {s = s} {q = q} c .Coordinates.stage =
  center-stage (suc s) (Coordinates.a c) (triangle s) q ∙ Coordinates.stage c
center {s = s} {p} {q} c .Coordinates.degree =
  cong (_+ (p + q + 3)) (sym (+-suc (Coordinates.k c) s)) ∙ Coordinates.degree c

incoming : ∀ {M s p q} (c : Coordinates M (suc s) p q)
  (a : ℕ) → a + suc (suc s) ≡ p → Coordinates M s a (q + suc s)
incoming c a position .Coordinates.a = Coordinates.a c
incoming c a position .Coordinates.k = suc (suc (Coordinates.k c))
incoming {s = s} {q = q} c a position .Coordinates.stage =
  arithmetic (Coordinates.a c) s (triangle s) q ∙ Coordinates.stage c
  where
  arithmetic : ∀ b s t q → (b + t) + (q + suc s) ≡ (b + (suc s + t)) + q
  arithmetic b s t q = solveℕ!
incoming {s = s} {p} {q} c a position .Coordinates.degree =
  arithmetic (Coordinates.k c) s a q
  ∙ cong (λ p → (Coordinates.k c + suc s) + (p + q + 3)) position
  ∙ Coordinates.degree c
  where
  arithmetic : ∀ k s a q → (suc (suc k) + s) + (a + (q + suc s) + 3)
    ≡ (k + suc s) + ((a + suc (suc s)) + q + 3)
  arithmetic k s a q = solveℕ!

outgoing : ∀ {M s p q} (c : Coordinates M (suc s) p q)
  (b : ℕ) → b + suc s ≡ q → Coordinates M s (p + suc (suc s)) b
outgoing {s = s} c b position .Coordinates.a = suc (s + suc (s + Coordinates.a c))
outgoing c b position .Coordinates.k = Coordinates.k c
outgoing {s = s} c b position .Coordinates.stage =
  arithmetic (Coordinates.a c) s (triangle s) b
  ∙ cong ((Coordinates.a c + triangle (suc s)) +_) position ∙ Coordinates.stage c
  where
  arithmetic : ∀ a s t b → (suc (s + suc (s + a)) + t) + b
    ≡ (a + (suc s + t)) + (b + suc s)
  arithmetic a s t b = solveℕ!
outgoing {s = s} {p = p} c b position .Coordinates.degree =
  arithmetic (Coordinates.k c) s p b
  ∙ cong (λ q → (Coordinates.k c + suc s) + (p + q + 3)) position ∙ Coordinates.degree c
  where
  arithmetic : ∀ k s p b → (k + s) + ((p + suc (suc s)) + b + 3)
    ≡ (k + suc s) + (p + (b + suc s) + 3)
  arithmetic k s p b = solveℕ!
