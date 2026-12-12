module Hopf.FiniteSum where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Nat using (ℕ; zero; suc; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Relation.Nullary using (yes; no)
import Hopf.Algebra as A

private
  fold-closed : ∀ {ℓ ℓ'} {X : Type ℓ} {P : X → Type ℓ'} (add : X → X → X)
    → (∀ x y → P x → P y → P (add x y)) → (n : ℕ) (f : (i : ℕ) → i ≤ n → X)
    → ((i : ℕ) (h : i ≤ n) → P (f i h)) → P (A.fold≤ n add f)
  fold-closed add combine zero f pf = pf 0 ≤-refl
  fold-closed {P = P} add combine (suc n) f pf = combine
    (A.fold≤ n add (λ i le → f i (≤-suc le))) (f (suc n) ≤-refl)
    (fold-closed {P = P} add combine n (λ i le → f i (≤-suc le)) (λ i le → pf i (≤-suc le)))
    (pf (suc n) ≤-refl)

-- Prove the property for A.foldJ itself, including the skipped diagonal j=i+1.
foldJ-closed : ∀ {ℓ ℓ'} {X : Type ℓ} (P : X → Type ℓ') (z : X) (add : X → X → X)
  → P z → (∀ x y → P x → P y → P (add x y)) → (k : ℕ) (f : A.J k → X)
  → ((t : A.J k) → P (f t)) → P (A.foldJ k z add f)
foldJ-closed P z add neutral combine k f pf = fold-closed {P = P} add combine k (λ j jk → A.fold≤ j add (λ i ij → A.pickJ k z f i j ij jk)) row
  where
  cell : ∀ i j (ij : i ≤ j) (jk : j ≤ k) → P (A.pickJ k z f i j ij jk)
  cell i j ij jk with discreteℕ j (suc i)
  ... | yes _ = neutral
  ... | no neq = pf (A.pairJ i j ij jk neq)
  row : ∀ j (jk : j ≤ k) → P (A.fold≤ j add (λ i ij → A.pickJ k z f i j ij jk))
  row j jk = fold-closed {P = P} add combine j (λ i ij → A.pickJ k z f i j ij jk) (λ i ij → cell i j ij jk)

