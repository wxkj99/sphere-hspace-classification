{-# OPTIONS --safe #-}
module Hopf.CycleModule where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (¬_; Dec; yes; no)
open import Hopf.Dimensions using (pow2)
open import Hopf.AdemPresentation

-- The l-th coordinate has degree d with d + 2^l = q. If there is no
-- such d the coordinate carries no data (in particular, no spurious A₀).
L : (j q : ℕ) → Type
L j q = (l : ℕ) → l ≤ j → (d : ℕ) → d + pow2 l ≡ q → Op d

boundaryTerm : ∀ {j q} → L j q → (l : ℕ) → l ≤ j → Dec (pow2 l ≤ q) → Op q
boundaryTerm v l le (no _) = zeroOp
boundaryTerm v l le (yes (d , p)) = subst Op p (v l le d p *A Sq (pow2 l))

boundaryCell : ∀ {j q} → L j q → (l : ℕ) → l ≤ j → Op q
boundaryCell {q = q} v l le = boundaryTerm v l le (≤Dec (pow2 l) q)

boundary : ∀ {j q} → L j q → Op q
boundary {j} {q} v = fold≤ j _+A_ (boundaryCell {j} {q} v)

Cycle : (j q : ℕ) → Type
Cycle j q = Σ (L j q) (λ v → boundary {j} {q} v ≡ zeroOp)

cycleDegree : ℕ → ℕ → ℕ
cycleDegree i j = pow2 i + pow2 j

record NormalizedFamily : Type where
  field
    cycles : (i j : ℕ) → i ≤ j → ¬ (j ≡ suc i) → Cycle j (cycleDegree i j)
    leading : ∀ i j le gap → cycles i j le gap .fst j ≤-refl (pow2 i) refl ≡ Sq (pow2 i)
open NormalizedFamily public
