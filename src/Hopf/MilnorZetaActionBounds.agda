{-# OPTIONS --safe #-}
module Hopf.MilnorZetaActionBounds where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; +-zero; +-suc; ·-identityˡ; ·-distribʳ; inj-m+)
  renaming (_+_ to _+ℕ_; _·_ to _·ℕ_)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; ≤-trans; ≤-sucℕ; ≤SumLeft; <-+ˡ; ¬-<-zero)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Hopf.Dimensions using (pow2; pow2-positive)

pow2-plus : ∀ m n → pow2 (m +ℕ n) ≡ pow2 m ·ℕ pow2 n
pow2-plus zero n = sym (·-identityˡ (pow2 n))
pow2-plus (suc m) n = cong₂ _+ℕ_ (pow2-plus m n) (pow2-plus m n)
  ∙ ·-distribʳ (pow2 m) (pow2 m) (pow2 n)

-- Slot zero is the unchanged generator.  Each subsequent slot comes
-- from the next stage of the finite total-action recurrence.
Slot : ℕ → Type
Slot c = Fin (suc c)

index : ∀ c → Slot c → ℕ
index c fz = c
index (suc c) (fs i) = index c i

cost : ∀ m c → Slot c → ℕ
cost m c fz = 0
cost m (suc c) (fs i) = pow2 (m +ℕ c) +ℕ cost m c i

index-bound : ∀ c i → index c i ≤ c
index-bound c fz = ≤-refl
index-bound (suc c) (fs i) = ≤-trans (index-bound c i) ≤-sucℕ

cost-bound : ∀ m c i → cost m c i < pow2 (m +ℕ c)
cost-bound m c fz = pow2-positive (m +ℕ c)
cost-bound m (suc c) (fs i) = subst (cost m (suc c) (fs i) <_)
  (sym (cong pow2 (+-suc m c))) (<-+ˡ (cost-bound m c i))

positive-lower : ∀ m c i → pow2 (m +ℕ c) ≤ cost m (suc c) (fs i)
positive-lower m c i = ≤SumLeft

first-positive : ∀ m c → cost m (suc c) (fs fz) ≡ pow2 (m +ℕ c)
first-positive m c = +-zero (pow2 (m +ℕ c))

cost-zero : ∀ m c i → cost m c i ≡ 0 → i ≡ fz
cost-zero m c fz p = refl
cost-zero m (suc c) (fs i) p = Empty.rec (¬-<-zero
  (≤-trans (pow2-positive (m +ℕ c))
    (subst (pow2 (m +ℕ c) ≤_) p (positive-lower m c i))))

first-unique : ∀ m c i → cost m (suc c) (fs i) ≡ pow2 (m +ℕ c) → i ≡ fz
first-unique m c i p = cost-zero m c i (inj-m+ (p ∙ sym (+-zero (pow2 (m +ℕ c)))))

private variable ℓ ℓ' : Level

module Sum (R : CommRing ℓ) where
  A = fst R
  open CommRingStr (snd R)

  sum : ∀ c → (Slot c → A) → A
  sum zero f = f fz
  sum (suc c) f = f fz + sum c (λ i → f (fs i))

  congruent : ∀ c f g → (∀ i → f i ≡ g i) → sum c f ≡ sum c g
  congruent zero f g e = e fz
  congruent (suc c) f g e = cong₂ _+_ (e fz) (congruent c _ _ (λ i → e (fs i)))

  constant-zero : ∀ c → sum c (λ _ → 0r) ≡ 0r
  constant-zero zero = refl
  constant-zero (suc c) = cong (0r +_) (constant-zero c) ∙ +IdL 0r

  all-zero : ∀ c f → (∀ i → f i ≡ 0r) → sum c f ≡ 0r
  all-zero c f e = congruent c f (λ _ → 0r) e ∙ constant-zero c

  multiply : ∀ c x f → x · sum c f ≡ sum c (λ i → x · f i)
  multiply zero x f = refl
  multiply (suc c) x f = ·DistR+ x (f fz) (sum c (λ i → f (fs i)))
    ∙ cong (x · f fz +_) (multiply c x (λ i → f (fs i)))

module Natural (R : CommRing ℓ) (S : CommRing ℓ') (f : fst R → fst S)
  (add : ∀ a b → f (CommRingStr._+_ (snd R) a b)
    ≡ CommRingStr._+_ (snd S) (f a) (f b)) where
  module A = Sum R
  module B = Sum S
  open CommRingStr (snd S)

  sum : ∀ c g → f (A.sum c g) ≡ B.sum c (λ i → f (g i))
  sum zero g = refl
  sum (suc c) g = add (g fz) (A.sum c (λ i → g (fs i)))
    ∙ cong (f (g fz) +_) (sum c (λ i → g (fs i)))
