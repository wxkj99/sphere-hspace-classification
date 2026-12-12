{-# OPTIONS --safe #-}
module Hopf.GradedFamily where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (Σ; _,_; fst; snd)

-- Read a family-valued endpoint of a path in a dependent sum.
-- Path induction handles the degree transport before any concrete
-- cohomology representative is substituted.
read-family : ∀ {ℓ} (H : ℕ → Type ℓ) (i j : ℕ) (x : H i)
  (f : (n : ℕ) → H n) → Path (Σ ℕ H) (i , x) (j , f j) → x ≡ f i
read-family H i j x f p =
  J (λ z _ → snd z ≡ f (fst z) → x ≡ f i) (λ q → q) p refl

opaque
  map-path : ∀ {ℓ ℓ'} {A : Type ℓ} {B : Type ℓ'} (f : A → B)
    {a b : A} → a ≡ b → f a ≡ f b
  map-path f p i = f (p i)
