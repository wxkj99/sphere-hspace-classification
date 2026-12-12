{-# OPTIONS --safe #-}
module Hopf.MilnorFinitePrefixSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
import Hopf.MilnorZetaProfileSums as Sums

left : ∀ {m r} → Fin m → Fin (m +ℕ r)
left fz = fz
left (fs i) = fs (left i)

right : ∀ m {r} → Fin r → Fin (m +ℕ r)
right zero i = i
right (suc m) i = fs (right m i)

left-value : ∀ {m r} (i : Fin m) → toℕ (left {r = r} i) ≡ toℕ i
left-value fz = refl
left-value (fs i) = cong suc (left-value i)

right-value : ∀ m {r} (i : Fin r) → toℕ (right m i) ≡ m +ℕ toℕ i
right-value zero i = refl
right-value (suc m) i = cong suc (right-value m i)

module At {ℓ} (R : CommRing ℓ) where
  module S = Sums.At R
  open CommRingStr (snd R) using (0r; _+_; +Assoc; +IdL; +IdR)

  split : ∀ m r (f : Fin (m +ℕ r) → fst R)
    → S.sum (m +ℕ r) f
      ≡ S.sum m (λ i → f (left i)) + S.sum r (λ i → f (right m i))
  split zero r f = sym (+IdL (S.sum r f))
  split (suc m) r f = cong (f fz +_) (split m r (λ i → f (fs i)))
    ∙ +Assoc (f fz) (S.sum m (λ i → f (fs (left i)))) (S.sum r (λ i → f (fs (right m i))))

  prefix : ∀ m r (f : Fin (m +ℕ r) → fst R)
    → (∀ i → f (right m i) ≡ 0r)
    → S.sum (m +ℕ r) f ≡ S.sum m (λ i → f (left i))
  prefix m r f gone = split m r f
    ∙ cong (S.sum m (λ i → f (left i)) +_) (S.all-zero r (λ i → f (right m i)) gone)
    ∙ +IdR (S.sum m (λ i → f (left i)))
