{-# OPTIONS --safe #-}
module Hopf.Dimensions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (Σ; _,_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (Dec; yes; no; ¬_)
import Cubical.Data.Empty as Empty

pow2 : ℕ → ℕ
pow2 zero = 1
pow2 (suc e) = pow2 e + pow2 e

Power : ℕ → Type
Power d = Σ ℕ (λ e → d ≡ pow2 e)

Allowed : ℕ → Type
Allowed d = (d ≡ 2) ⊎ ((d ≡ 4) ⊎ (d ≡ 8))

pow2-positive : ∀ e → 1 ≤ pow2 e
pow2-positive zero = ≤-refl
pow2-positive (suc e) = ≤-trans (pow2-positive e) ≤SumLeft

pow2-mono : ∀ {m n} → m ≤ n → pow2 m ≤ pow2 n
pow2-mono {m} (r , p) = subst (λ v → pow2 m ≤ pow2 v) p (go r)
  where
  go : ∀ t → pow2 m ≤ pow2 (t + m)
  go zero = ≤-refl
  go (suc t) = ≤-trans (go t) ≤SumLeft

positive-pred : ∀ w → 1 ≤ w → suc (predℕ w) ≡ w
positive-pred zero impossible = Empty.rec (¬-<-zero impossible)
positive-pred (suc _) _ = refl

private
  bound : ∀ e → e ≤ pow2 e
  bound zero = zero-≤
  bound (suc e) = ≤-+-≤ (pow2-positive e) (bound e)

  -- Search 0,...,b, returning either a witness or a bounded exclusion.
  scan : (d b : ℕ) → Power d ⊎ ((e : ℕ) → e ≤ b → ¬ (d ≡ pow2 e))
  scan d zero with discreteℕ d 1
  ... | yes p = inl (0 , p)
  ... | no np = inr λ e e≤0 p → np (p ∙ cong pow2 (≤-antisym e≤0 zero-≤))
  scan d (suc b) with discreteℕ d (pow2 (suc b)) | scan d b
  ... | yes p | _ = inl (suc b , p)
  ... | no _ | inl w = inl w
  ... | no np | inr prev = inr exclude
    where
    exclude : (e : ℕ) → e ≤ suc b → ¬ (d ≡ pow2 e)
    exclude e le p with ≤-split le
    ... | inl smaller = prev e (pred-≤-pred smaller) p
    ... | inr same = np (p ∙ cong pow2 same)

power? : (d : ℕ) → Dec (Power d)
power? d with scan d d
... | inl w = yes w
... | inr none = no λ { (e , p) → none e (subst (e ≤_) (sym p) (bound e)) p }

-- Large powers are indexed by k = 3 + t; d = 2^(k+1).
Large : ℕ → Type
Large d = Σ ℕ (λ t → d ≡ pow2 (4 + t))

classify : (k : ℕ) → Allowed (2 + k) ⊎ ((¬ Power (2 + k)) ⊎ Large (2 + k))
classify k with power? (2 + k)
... | no np = inr (inl np)
... | yes (zero , p) = Empty.rec (snotz (injSuc p))
... | yes (suc zero , p) = inl (inl p)
... | yes (suc (suc zero) , p) = inl (inr (inl p))
... | yes (suc (suc (suc zero)) , p) = inl (inr (inr p))
... | yes (suc (suc (suc (suc t))) , p) = inr (inr (t , p))
