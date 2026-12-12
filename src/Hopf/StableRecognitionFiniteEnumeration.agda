{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionFiniteEnumeration where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; _+_; _·_; +-zero)
import Cubical.Data.SumFin as Fin
import Hopf.StableRecognitionFiniteExponents as Exponents
import Hopf.StableRecognitionSortedCounts as Sorting

-- A finite enumeration itself supplies an injective sorting key.  The
-- same key is used on both sides, so equality of multiplicities gives
-- equality of the two sorted expansions without choosing a permutation.
module On (X : Type) (N M : ℕ)
  (left : X ≃ Fin.Fin N) (right : X ≃ Fin.Fin M) where
  key : X → ℕ
  key x = Fin.toℕ (fst left x)

  key-injective : (x y : X) → key x ≡ key y → x ≡ y
  key-injective x y p = isoFunInjective (equivToIso left) x y (Fin.toℕ-injective p)

  module S = Sorting.On X key key-injective
  module L = Exponents.On X key key-injective N left
  module R = Exponents.On X key key-injective M right

  same-expansion : (f : X → ℕ) → fst (L.normalize f) ≡ fst (R.normalize f)
  same-expansion f = S.counts-injective _ _ (snd (L.normalize f)) (snd (R.normalize f))
    (λ x → funExt⁻ (L.counts-normalize f) x ∙ sym (funExt⁻ (R.counts-normalize f) x))

  weighted-sum : (weight exponent : X → ℕ)
    → Fin.totalSum (λ i → exponent (invEq left i) · weight (invEq left i))
      ≡ Fin.totalSum (λ i → exponent (invEq right i) · weight (invEq right i))
  weighted-sum weight exponent = sym (LW.degree-normalize exponent)
    ∙ cong LW.degree (same-expansion exponent)
    ∙ RW.degree-normalize exponent
    where
    module LW = L.Weighted weight
    module RW = R.Weighted weight

  total-sum : (value : X → ℕ)
    → Fin.totalSum (λ i → value (invEq left i))
      ≡ Fin.totalSum (λ i → value (invEq right i))
  total-sum value =
    cong Fin.totalSum (funExt λ i → sym (+-zero (value (invEq left i))))
    ∙ weighted-sum value (λ _ → 1)
    ∙ cong Fin.totalSum (funExt λ i → +-zero (value (invEq right i)))

