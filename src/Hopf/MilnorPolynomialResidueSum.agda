{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialResidueSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; injSuc)
open import Cubical.Data.Bool using (Bool; false; _⊕_; ⊕-identityʳ)
open import Cubical.Data.FinData.Base using (Fin; toℕ) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (znots; snotz; inj-toℕ)
open import Cubical.Relation.Nullary using (¬_)
open import Hopf.MilnorPrefixParity using (Mask; join)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorZetaProfileSums as Sums

sumBits : ∀ n → (Fin n → Bool) → Bool
sumBits zero f = false
sumBits (suc n) f = f fz ⊕ sumBits n (λ i → f (fs i))

sum-zero : ∀ n f → (∀ i → f i ≡ false) → sumBits n f ≡ false
sum-zero zero f gone = refl
sum-zero (suc n) f gone = cong₂ _⊕_ (gone fz) (sum-zero n (λ i → f (fs i)) (λ i → gone (fs i)))

sum-only : ∀ n f (k : Fin n) b → f k ≡ b
  → (∀ i → ¬ (i ≡ k) → f i ≡ false) → sumBits n f ≡ b
sum-only (suc n) f fz b hit miss = cong₂ _⊕_ hit
  (sum-zero n (λ i → f (fs i)) (λ i → miss (fs i) snotz)) ∙ ⊕-identityʳ b
sum-only (suc n) f (fs k) b hit miss = cong₂ _⊕_ (miss fz znots)
  (sum-only n (λ i → f (fs i)) k b hit
    (λ i apart → miss (fs i) (λ same → apart (inj-toℕ (injSuc (cong toℕ same))))))

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module B = Blocks.At N
  module S = Sums.At ring

  coefficient-sum : ∀ n f v → C.coefficient (S.sum n f) v ≡ sumBits n (λ i → C.coefficient (f i) v)
  coefficient-sum zero f v = refl
  coefficient-sum (suc n) f v = cong (C.coefficient (f fz) v ⊕_)
    (coefficient-sum n (λ i → f (fs i)) v)

  module Family (m n : ℕ) (masks : Fin n → Mask m N)
    (injective : ∀ i k → masks i ≡ masks k → i ≡ k) where
    collect : (Fin n → P) → P
    collect f = S.sum n (λ i → B.include m (masks i) (f i))

    opaque
      read : ∀ f k v → C.coefficient (collect f) (join m v (masks k)) ≡ C.coefficient (f k) v
      read f k v = coefficient-sum n (λ i → B.include m (masks i) (f i)) (join m v (masks k))
        ∙ sum-only n (λ i → C.coefficient (B.include m (masks i) (f i)) (join m v (masks k))) k
            (C.coefficient (f k) v) (B.coefficient-include m (masks k) (f k) v)
            (λ i apart → B.coefficient-other m (masks i) (masks k)
              (λ same → apart (injective i k same)) (f i) v)

      zero-kernel : ∀ f → collect f ≡ z → ∀ k → f k ≡ z
      zero-kernel f gone k = C.zero-kernel (f k) λ v → sym (read f k v)
        ∙ cong (λ p → C.coefficient p (join m v (masks k))) gone

      separates : ∀ f g → collect f ≡ collect g → ∀ k → f k ≡ g k
      separates f g same k = C.separates (f k) (g k) λ v → sym (read f k v)
        ∙ cong (λ p → C.coefficient p (join m v (masks k))) same ∙ read g k v

      outside : ∀ f s → (∀ i → ¬ (masks i ≡ s)) → ∀ v → C.coefficient (collect f) (join m v s) ≡ false
      outside f s absent v = coefficient-sum n (λ i → B.include m (masks i) (f i)) (join m v s)
        ∙ sum-zero n (λ i → C.coefficient (B.include m (masks i) (f i)) (join m v s))
          (λ i → B.coefficient-other m (masks i) s (absent i) (f i) v)
