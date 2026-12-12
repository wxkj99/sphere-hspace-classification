{-# OPTIONS --safe #-}
module Hopf.GeometricAdemRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Relation.Nullary using (¬_; yes; no)
import Cubical.Data.Empty as Empty
open import Cubical.Tactics.NatSolver using (solveℕ!)
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.GeometricAdemScalar

residue : ℕ → ℕ → ℕ → Bool
residue a b p = kernel a p 0 (b + b)

private
  small : ∀ {i a b} → i + i ≤ a → a < b + b → i < b
  small {i} {a} {b} p q with i ≟ b
  ... | lt t = t
  ... | eq t = Empty.rec (<-asym q (subst (λ j → j + j ≤ a) t p))
  ... | gt t = Empty.rec (<-asym q (≤-trans (≤-+-≤ (<-weaken t) (<-weaken t)) p))

  balance : ∀ j i h k a b → j + i ≡ a + b → k + (i + i) ≡ a → h + suc i ≡ b
       → j + suc h ≡ (b + b) + k
  balance j i h k a b ji ki hi = inj-+m {m = i}
    ((j + suc h) + i ≡⟨ solveℕ! ⟩ (j + i) + suc h
     ≡⟨ cong (_+ suc h) (ji ∙ cong₂ _+_ (sym ki) (sym hi)) ⟩
     (k + (i + i) + (h + suc i)) + suc h ≡⟨ solveℕ! ⟩
     (((h + suc i) + (h + suc i)) + k) + i
     ≡⟨ cong (λ t → ((t + t) + k) + i) hi ⟩ ((b + b) + k) + i ∎)

-- Left column of the normalized master polynomial z^(2i)(1+z)^j.
left-in : ∀ a b j i → j + i ≡ a + b → a < b + b → i + i ≤ a →
  probe (residue a b) (i + i) j ≡ choose₂ (b ∸ suc i) (a ∸ (i + i))
left-in a b j i ji range inside = probe-kernel a (i + i) j (b + b)
  ∙ kernel-in a (i + i) j (b + b) inside
  ∙ reflectB j (b + b) (a ∸ (i + i)) (b ∸ suc i)
      (balance j i _ _ a b ji (≤-∸-+-cancel inside) (≤-∸-+-cancel (small inside range)))

left-out : ∀ a b j i → ¬ (i + i ≤ a) → probe (residue a b) (i + i) j ≡ false
left-out a b j i nole with (i + i) ≟ a
... | lt t = Empty.rec (nole (<-weaken t))
... | eq t = Empty.rec (nole (0 , t))
... | gt t = probe-kernel a (i + i) j (b + b) ∙ kernel-out a (i + i) j (b + b) t

-- Swapped column z^j(1+z)^(2i) is a Kronecker delta under the SAME test.
right-hit : ∀ a b j → j + b ≡ a + b → probe (residue a b) j (b + b) ≡ true
right-hit a b j ji = probe-kernel a j (b + b) (b + b)
  ∙ cong (λ t → kernel a t (b + b) (b + b)) (inj-+m {l = j} {m = b} {n = a} ji)
  ∙ kernel-in a a (b + b) (b + b) ≤-refl
  ∙ cong (B (b + b) (b + b)) (n∸n a) ∙ B0 (b + b) (b + b)

right-miss : ∀ a b j i → j + i ≡ a + b → ¬ (i ≡ b) → probe (residue a b) j (i + i) ≡ false
right-miss a b j i ji neq = probe-kernel a j (i + i) (b + b) ∙ finish
  where
  finish : kernel a j (i + i) (b + b) ≡ false
  finish with j ≟ a
  ... | gt t = kernel-out a j (i + i) (b + b) t
  ... | eq t = Empty.rec (neq (inj-m+ (cong (_+ i) (sym t) ∙ ji)))
  ... | lt (r , e) = kernel-in a j (i + i) (b + b) (<-weaken (r , e))
    ∙ cong (B (i + i) (b + b)) (cong (_∸ j) (sym eq-a) ∙ +∸ (suc r) j)
    ∙ positiveB (i + i) (b + b) (suc r + suc r) (cong₂ _+_ eq-i eq-i ∙ solveℕ!) (suc r)
    ∙ central r
    where
    eq-a : suc r + j ≡ a
    eq-a = sym (+-suc r j) ∙ e
    eq-i : i ≡ suc r + b
    eq-i = inj-m+ {m = j} (ji ∙ cong (_+ b) (sym eq-a) ∙ solveℕ!)
