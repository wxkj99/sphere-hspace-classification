{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionFiniteCommutativeProducts where

-- Finite products in an actual commutative monoid are independent of
-- the chosen enumeration.  This compares product VALUES, not merely
-- their natural-number degrees.  No permutation is chosen.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Data.Unit using (tt)
import Cubical.Data.SumFin as Fin
import Hopf.StableRecognitionFiniteEnumeration as Enumeration
import Hopf.StableRecognitionFiniteExponents as Exponents

module Over (Y : Type) (unit : Y) (_*_ : Y → Y → Y)
  (assoc : (a b c : Y) → (a * b) * c ≡ a * (b * c))
  (comm : (a b : Y) → a * b ≡ b * a)
  (left-unit : (a : Y) → unit * a ≡ a)
  (right-unit : (a : Y) → a * unit ≡ a) where

  product : (n : ℕ) → (Fin.Fin n → Y) → Y
  product zero value = unit
  product (suc n) value = value (inl tt) * product n (λ i → value (inr i))

  module Expansion (X : Type) (key : X → ℕ)
    (key-injective : (x y : X) → key x ≡ key y → x ≡ y)
    (N : ℕ) (enumeration : X ≃ Fin.Fin N) (value : X → Y) where
    private
      module E = Exponents.On X key key-injective N enumeration
      module F = E.S.Fold unit _*_ assoc comm value

      append : (xs ys : List X) → F.fold (xs ++ ys) ≡ F.fold xs * F.fold ys
      append [] ys = sym (left-unit (F.fold ys))
      append (x ∷ xs) ys = cong (value x *_) (append xs ys)
        ∙ sym (assoc (value x) (F.fold xs) (F.fold ys))

      expanded-one : (n : ℕ) (name : Fin.Fin n → X)
        → F.fold (E.expand n name (λ _ → 1))
          ≡ product n (λ i → value (name i))
      expanded-one zero name = refl
      expanded-one (suc n) name = append _ _
        ∙ cong₂ _*_ (right-unit (value (name (inl tt))))
            (expanded-one n (λ i → name (inr i)))

    normalized-one : F.fold (fst (E.normalize (λ _ → 1)))
      ≡ product N (λ i → value (invEq enumeration i))
    normalized-one = F.fold-sort (E.expanded (λ _ → 1))
      ∙ expanded-one N (invEq enumeration)

  module Reindex (X : Type) (N M : ℕ)
    (left : X ≃ Fin.Fin N) (right : X ≃ Fin.Fin M) where
    private
      module E = Enumeration.On X N M left right

    equal : (value : X → Y)
      → product N (λ i → value (invEq left i))
        ≡ product M (λ i → value (invEq right i))
    equal value = sym L.normalized-one
      ∙ cong F.fold (E.same-expansion (λ _ → 1))
      ∙ R.normalized-one
      where
      module F = E.S.Fold unit _*_ assoc comm value
      module L = Expansion X E.key E.key-injective N left value
      module R = Expansion X E.key E.key-injective M right value
