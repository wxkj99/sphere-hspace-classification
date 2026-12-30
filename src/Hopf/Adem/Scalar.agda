{-# OPTIONS --safe #-}
module Hopf.Adem.Scalar where

open import Basics
open import Cubical.Algebra.AbGroup.Base using (move4)
open import Hopf.Dimensions using (double-as-sum)
open import Hopf.Adem.Binary using (norm)
open import Hopf.Adem.Parity using (above-row; choose₂; ⊕-self)
open import Cubical.Data.Bool.Properties using (⊕-invol; ⊕-comm)

private
  diag : ∀ n → choose₂ n n ≡ true
  diag zero = refl
  diag (suc n) = cong₂ _⊕_ (diag n) (above-row n (suc n) ≤-refl)

  mirror : ∀ k h → choose₂ (k + h) k ≡ choose₂ (k + h) h
  mirror zero h = sym (diag h)
  mirror (suc k) zero = cong (λ n → choose₂ (suc n) (suc k)) (+-zero k) ∙ diag (suc k)
  mirror (suc k) (suc h) = cong₂ _⊕_ (mirror k (suc h))
    (cong (λ n → choose₂ n (suc k)) (+-suc k h) ∙ mirror (suc k) h
     ∙ cong (λ n → choose₂ n h) (sym (+-suc k h))) ∙ ⊕-comm (choose₂ (k + suc h) (suc h)) (choose₂ (k + suc h) h)

central : ∀ k → choose₂ (suc k + suc k) (suc k) ≡ false
central k = cong₂ _⊕_ (mirror k (suc k)) refl ∙ ⊕-self (choose₂ (k + suc k) (suc k))

-- B n v k is the coefficient of zᵏ in (1+z)^(n−v), including negative exponents.
B : ℕ → ℕ → ℕ → Bool
B n zero k = choose₂ n k
B zero (suc v) k = choose₂ (k + v) k
B (suc n) (suc v) k = B n v k

B0 : ∀ n v → B n v 0 ≡ true
B0 n zero = refl
B0 zero (suc v) = refl
B0 (suc n) (suc v) = B0 n v

balanceB : ∀ n v k → B n v k ⊕ B (suc n) v (suc k) ≡ B n v (suc k)
balanceB n zero k = ⊕-invol (choose₂ n k) (choose₂ n (suc k))
balanceB (suc n) (suc v) k = balanceB n v k
balanceB zero (suc zero) k = cong (_⊕ false) (cong (λ n → choose₂ n k) (+-zero k) ∙ diag k)
  ∙ sym (cong (λ n → choose₂ n (suc k)) (+-zero (suc k)) ∙ diag (suc k))
balanceB zero (suc (suc v)) k =
  cong (λ n → choose₂ (k + suc v) k ⊕ choose₂ n (suc k)) (sym (+-suc k v))

-- When n ≥ v both coefficients are above the diagonal.
reflectB : ∀ n v k h → n + suc h ≡ v + k → B n v k ≡ choose₂ h k
reflectB n zero k h e = above-row n k (h , +-comm h (suc n) ∙ sym (+-suc n h) ∙ e)
                        ∙ sym (above-row h k (n , e))
reflectB zero (suc v) k h e = cong (λ j → choose₂ j k) (+-comm k v ∙ sym (injSuc e))
reflectB (suc n) (suc v) k h e = reflectB n v k h (injSuc e)

positiveB : ∀ n v h → n ≡ h + v → ∀ k → B n v k ≡ choose₂ h k
positiveB n zero h e k = cong (λ j → choose₂ j k) (e ∙ +-zero h)
positiveB zero (suc v) h e k = Empty.rec (snotz (sym (e ∙ +-suc h v)))
positiveB (suc n) (suc v) h e = positiveB n v h (injSuc (e ∙ +-suc h v))

-- Coefficient of z^a in z^p(1+z)^(e-v), zero if the shift overshoots.
kernel : (a p e v : ℕ) → Bool
kernel a zero e v = B e v a
kernel zero (suc p) e v = false
kernel (suc a) (suc p) e v = kernel a p e v

private
  kstep : ∀ a p e v → kernel a (suc p) e v ⊕ kernel a p (suc e) v ≡ kernel a p e v
  kstep zero (suc p) e v = refl
  kstep (suc a) (suc p) e v = kstep a p e v
  kstep zero zero e v = B0 (suc e) v ∙ sym (B0 e v)
  kstep (suc a) zero e v = balanceB e v a

Residue = ℕ × ℕ

probe : Residue → ℕ → ℕ → Bool
probe (a , v) p e = kernel a p e v

step : ∀ f p e → probe f (suc p) e ⊕ probe f p (suc e) ≡ probe f p e
step (a , v) p e = kstep a p e v

residue : ℕ → ℕ → Residue
residue a b = a , b + b

private
  -- The step (a,b,i) ↦ (a−2,b−1,i−1) preserves n−v.
  reduce : ∀ a b i n v → n + (i + b) ≡ a + v → a < doubleℕ b
    → kernel a (doubleℕ i) n v ≡ norm a b i
  reduce a zero i n v _ small = Empty.rec (¬-<-zero small)
  reduce a (suc b) zero n v p _ = reflectB n v a b (p ∙ +-comm a v)
  reduce zero (suc b) (suc i) n v p _ = refl
  reduce 1 (suc b) (suc i) n v p _ = refl
  reduce (suc (suc a)) (suc b) (suc i) n v p small =
    reduce a b i n v (injSuc (injSuc (sym shift ∙ p))) (pred-≤-pred (pred-≤-pred small))
    where
    shift : n + (suc i + suc b) ≡ suc (suc (n + (i + b)))
    shift = cong (λ y → n + suc y) (+-suc i b) ∙ +-suc n _ ∙ cong suc (+-suc n _)

left-coefficient : ∀ a b j i → j + i ≡ a + b → a < b + b →
  probe (residue a b) (i + i) j ≡ norm a b i
left-coefficient a b j i e lt = cong (λ p → kernel a p j (b + b)) (sym (double-as-sum i))
  ∙ reduce a b i j (b + b) (+-assoc j i b ∙ cong (_+ b) e ∙ sym (+-assoc a b b))
    (subst (a <_) (sym (double-as-sum b)) lt)

-- In the swapped orientation the same test is a Kronecker delta.
right-hit : ∀ a b j → j + b ≡ a + b → probe (residue a b) j (b + b) ≡ true
right-hit a b j ji = cong (λ p → kernel a p (b + b) (b + b)) (inj-+m {m = b} ji) ∙ diagonal a
  where
  diagonal : ∀ k → kernel k k (b + b) (b + b) ≡ true
  diagonal zero = B0 (b + b) (b + b)
  diagonal (suc k) = diagonal k

right-miss : ∀ a b j i → j + i ≡ a + b → ¬ (i ≡ b) → probe (residue a b) j (i + i) ≡ false
right-miss 0 b 0 i p ne = Empty.rec (ne p)
right-miss 0 b (suc j) i _ _ = refl
right-miss (suc a) b (suc j) i p ne = right-miss a b j i (injSuc p) ne
right-miss (suc a) b zero i p ne =
  positiveB (i + i) (b + b) (suc a + suc a)
  (cong₂ _+_ p p ∙ move4 (suc a) b (suc a) b _+_ +-assoc +-comm) (suc a) ∙ central a

-- The factor (uv)ᵐ shifts the coefficient index and the divisor exponent by m.
test : ℕ → ℕ → ℕ → Residue
test m a b = (m + a) , (m + (b + b))

private
  unshift : ∀ m a p e v → kernel (m + a) (m + p) (m + e) (m + v) ≡ kernel a p e v
  unshift m a p e v = left m a p (m + e) (m + v) ∙ right a p m e v
    where
    left : ∀ m k p e v → kernel (m + k) (m + p) e v ≡ kernel k p e v
    left zero k p e v = refl
    left (suc m) k p e v = left m k p e v
    right : ∀ k p m e v → kernel k p (m + e) (m + v) ≡ kernel k p e v
    right k zero zero e v = refl
    right k zero (suc m) e v = right k zero m e v
    right zero (suc p) m e v = refl
    right (suc k) (suc p) m e v = right k p m e v

strip : ∀ m a b p e → probe (test m a b) (m + p) (m + e) ≡ probe (residue a b) p e
strip m a b p e = unshift m a p e (b + b)

offsets : ∀ m d i j p q → p + i ≡ m → q + j ≡ i + m → j + i ≡ d
  → Path (ℕ × ℕ) (q + d , p + d) (m + (i + i) , m + (d ∸ i))
offsets m d i j p q a b c = cong₂ _,_
  (cong (q +_) (sym c) ∙ +-assoc q j i ∙ cong (_+ i) (b ∙ +-comm i m) ∙ sym (+-assoc m i i))
  (cong (p +_) (sym c ∙ +-comm j i) ∙ +-assoc p i j
    ∙ cong₂ _+_ a (inj-+m {m = i} (c ∙ sym (≤-∸-+-cancel (j , c)))))
