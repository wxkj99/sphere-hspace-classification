{-# OPTIONS --safe #-}
module Hopf.Adem.Parity where

open import Basics
open import Cubical.Data.Bool.Properties using (⊕-identityʳ)
open import Hopf.Dimensions using (pow2; double-as-sum)

choose₂ : ℕ → ℕ → Bool
choose₂ n       zero    = true
choose₂ zero    (suc r) = false
choose₂ (suc n) (suc r) = choose₂ n r ⊕ choose₂ n (suc r)

above-row : ∀ n k → n < k → choose₂ n k ≡ false
above-row n zero h = Empty.rec (¬-<-zero h)
above-row zero (suc k) h = refl
above-row (suc n) (suc k) h = cong₂ _⊕_ (above-row n k (pred-≤-pred h)) (above-row n (suc k) (suc-< h))

⊕-self : ∀ x → x ⊕ x ≡ false
⊕-self false = refl
⊕-self true = refl

-- Adjacent entries in an odd row agree in pairs, so the next row has zero odd columns.
mutual
  choose-even : ∀ n r → choose₂ (doubleℕ n) (doubleℕ r) ≡ choose₂ n r
  choose-even zero zero = refl
  choose-even zero (suc r) = refl
  choose-even (suc n) zero = refl
  choose-even (suc n) (suc r) = cong₂ _⊕_ (choose-odd n r) (choose-odd-even n (suc r))

  choose-even-odd : ∀ n r → choose₂ (doubleℕ n) (suc (doubleℕ r)) ≡ false
  choose-even-odd zero r = refl
  choose-even-odd (suc n) r = cong₂ _⊕_ (choose-odd-even n r) (choose-odd n r)
    ∙ ⊕-self (choose₂ n r)

  choose-odd-even : ∀ n r → choose₂ (suc (doubleℕ n)) (doubleℕ r) ≡ choose₂ n r
  choose-odd-even n zero = refl
  choose-odd-even n (suc r) = cong₂ _⊕_ (choose-even-odd n r) (choose-even n (suc r))

  choose-odd : ∀ n r → choose₂ (suc (doubleℕ n)) (suc (doubleℕ r)) ≡ choose₂ n r
  choose-odd n r = cong₂ _⊕_ (choose-even n r) (choose-even-odd n r) ∙ ⊕-identityʳ (choose₂ n r)

split-parity : ∀ n → Σ[ k ∈ ℕ ] ((n ≡ doubleℕ k) ⊎ (n ≡ suc (doubleℕ k)))
split-parity zero = 0 , inl refl
split-parity (suc n) with split-parity n
... | k , inl p = k , inr (cong suc p)
... | k , inr p = suc k , inl (cong suc p)

private
  shrink : ∀ {i n} → doubleℕ i < doubleℕ n → i < n
  shrink {i} {zero} p = Empty.rec (¬-<-zero p)
  shrink {zero} {suc n} p = zero-<suc
  shrink {suc i} {suc n} p = suc-≤-suc (shrink (pred-≤-pred (pred-≤-pred p)))

  Full : ℕ → Type
  Full n = ∀ r → r < n → choose₂ (predℕ n) r ≡ true

  extend : ∀ n → Full n → Full (doubleℕ n)
  extend zero _ r p = Empty.rec (¬-<-zero p)
  extend (suc n) h r p with split-parity r
  ... | i , inl e = cong (choose₂ _) e ∙ choose-odd-even n i ∙ h i (shrink (subst (_< _) e p))
  ... | i , inr e = cong (choose₂ _) e ∙ choose-odd n i ∙ h i (shrink (suc-< (subst (_< _) e p)))

all-ones : ∀ a → Full (pow2 a)
all-ones zero zero _ = refl
all-ones zero (suc r) p = Empty.rec (¬-<-zero (pred-≤-pred p))
all-ones (suc a) = subst Full (double-as-sum (pow2 a)) (extend (pow2 a) (all-ones a))
