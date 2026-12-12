{-# OPTIONS --safe #-}
module Hopf.MilnorProfileAdmissibles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +∸; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.Unit using (tt)
open import Hopf.StableRecognitionIndices using (Admissible)
open import Hopf.MilnorAdmissibleTargets using (repeat; targets)

-- The entries are the multiplicities of ξ₁, ξ₂, ... .  Empty trailing
-- multiplicities are removed from the associated admissible word.
profile : List ℕ → List ℕ
profile [] = []
profile (r ∷ rs) = repeat r 1 ++ map suc (profile rs)

terminal : ℕ → List ℕ
terminal zero = []
terminal (suc r) = suc r ∷ []

extend : ℕ → List ℕ → List ℕ
extend r [] = terminal r
extend r (b ∷ w) = (r + (b + b)) ∷ b ∷ w

word : List ℕ → List ℕ
word [] = []
word (r ∷ rs) = extend r (word rs)

private
  extend-admissible : ∀ r w → Admissible w → Admissible (extend r w)
  extend-admissible zero [] p = tt
  extend-admissible (suc r) [] p = zero-<suc
  extend-admissible r (b ∷ w) p = ≤SumRight {n = b + b} {k = r} , p

  append-empty : ∀ {A : Type} (xs : List A) → xs ++ [] ≡ xs
  append-empty [] = refl
  append-empty (x ∷ xs) = cong (x ∷_) (append-empty xs)

  extend-targets : ∀ r w → targets (extend r w) ≡ repeat r 1 ++ map suc (targets w)
  extend-targets zero [] = refl
  extend-targets (suc r) [] = refl
  extend-targets r (b ∷ w) = cong (λ n → repeat n 1 ++ map suc (targets (b ∷ w))) (+∸ r (b + b))

word-admissible : ∀ rs → Admissible (word rs)
word-admissible [] = tt
word-admissible (r ∷ rs) = extend-admissible r (word rs) (word-admissible rs)

word-targets : ∀ rs → targets (word rs) ≡ profile rs
word-targets [] = refl
word-targets (r ∷ rs) = extend-targets r (word rs)
  ∙ cong (λ cs → repeat r 1 ++ map suc cs) (word-targets rs)

-- Keeping the requested prefix length remembers trailing zero exponents.
decode : ℕ → List ℕ → List ℕ
decode zero w = []
decode (suc n) [] = 0 ∷ decode n []
decode (suc n) (a ∷ []) = a ∷ decode n []
decode (suc n) (a ∷ b ∷ w) = (a ∸ (b + b)) ∷ decode n (b ∷ w)

decode-extend : ∀ n r w → decode (suc n) (extend r w) ≡ r ∷ decode n w
decode-extend n zero [] = refl
decode-extend n (suc r) [] = refl
decode-extend n r (b ∷ w) = cong (_∷ decode n (b ∷ w)) (+∸ r (b + b))

recover : ∀ rs → decode (length rs) (word rs) ≡ rs
recover [] = refl
recover (r ∷ rs) = decode-extend (length rs) r (word rs) ∙ cong (r ∷_) (recover rs)

word-injective : ∀ rs ss → length rs ≡ length ss → word rs ≡ word ss → rs ≡ ss
word-injective rs ss sizes equal = sym (recover rs)
  ∙ cong (decode (length rs)) equal
  ∙ cong (λ n → decode n (word ss)) sizes ∙ recover ss
