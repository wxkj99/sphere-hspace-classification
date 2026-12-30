{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}
module Sphere.Lattice.Index where

open import Cubical.Foundations.Prelude using (SSet; ℓ-zero; I)

open import Cubical.Data.Nat using (ℕ; zero; suc)

-- Interval expressions use strict numerals. Estimates use their natural number indices.
mutual
  record N : SSet ℓ-zero where
    inductive
    constructor box
    field
      card : ℕ
      tag : Witness card

  data Witness : ℕ → SSet ℓ-zero where
    nil : Witness zero
    cons : ∀ n → Witness (suc (N.card n))

open N public
pattern z = box _ nil
pattern s x = box _ (cons x)

one two : N
one = s z
two = s one

record U : SSet ℓ-zero where
  constructor tt

infixr 4 _×ᵇ_ _,ᵇ_
record _×ᵇ_ (A B : SSet ℓ-zero) : SSet ℓ-zero where
  constructor _,ᵇ_
  field
    head : A
    tail : B
open _×ᵇ_ public

infix 5 _≐_
data _≐_ {A : SSet ℓ-zero} (x : A) : A → SSet ℓ-zero where
  rfl : x ≐ x

private variable
  A B : SSet ℓ-zero
  a b c : A

infixr 6 _⨟_
_⨟_ : a ≐ b → b ≐ c → a ≐ c
rfl ⨟ p = p

rev : a ≐ b → b ≐ a
rev rfl = rfl

ap : (f : A → B) {x y : A} → x ≐ y → f x ≐ f y
ap f rfl = rfl

infix 5 _≐ᴵ_
data _≐ᴵ_ (x : I) : I → SSet ℓ-zero where
  rflᴵ : x ≐ᴵ x

data Dim : SSet ℓ-zero where
  zeroD : Dim
  sucD : Dim → Dim

weight : Dim → N
weight zeroD = z
weight (sucD n) = s (weight n)

rank : Dim → ℕ
rank n = card (weight n)

data Ix : Dim → SSet ℓ-zero where
  first : {n : Dim} → Ix (sucD n)
  next : {n : Dim} → Ix n → Ix (sucD n)

Vec : SSet ℓ-zero → Dim → SSet ℓ-zero
Vec A zeroD = U
Vec A (sucD n) = A ×ᵇ Vec A n

lookup : ∀ {n} → Vec A n → Ix n → A
lookup {n = sucD n} x first = head x
lookup {n = sucD n} x (next i) = lookup {n = n} (tail x) i

repeat : (n : Dim) → A → Vec A n
repeat zeroD x = tt
repeat (sucD n) x = x ,ᵇ repeat n x

infixr 3 _⊎_
data _⊎_ (A B : SSet ℓ-zero) : SSet ℓ-zero where
  inl : A → A ⊎ B
  inr : B → A ⊎ B

data Bit : SSet ℓ-zero where
  plus minus : Bit
