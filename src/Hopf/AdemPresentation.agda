{-# OPTIONS --safe #-}
module Hopf.AdemPresentation where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; +-zero; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool.Base using (Bool; true; false; _⊕_)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.HITs.SetQuotients as Q

-- Finite fold over 0,...,k inclusive. In the base case 0 occurs once.
fold≤ : ∀ {ℓ} {X : Type ℓ} (k : ℕ) → (X → X → X)
      → ((n : ℕ) → n ≤ k → X) → X
fold≤ zero    op f = f 0 ≤-refl
fold≤ (suc k) op f = op (fold≤ k op (λ n p → f n (≤-suc p))) (f (suc k) ≤-refl)

-- Graded terms *before* quotienting, composed rightmost first.
data Raw : ℕ → Type where
  nul : ∀ {n} → Raw n
  sq  : (r : ℕ) → Raw r                 -- sq 0 is the unit
  add : ∀ {n} → Raw n → Raw n → Raw n
  mul : ∀ {m n} → Raw m → Raw n → Raw (m + n)

choose₂ : ℕ → ℕ → Bool
choose₂ n       zero    = true
choose₂ zero    (suc r) = false
choose₂ (suc n) (suc r) = choose₂ n r ⊕ choose₂ n (suc r)

-- Filtering 2u ≤ a gives exactly the usual upper bound floor(a/2).
-- In the Adem range a < 2b this also implies u < b.
ademTerm : (a b u : ℕ) → u ≤ a → Raw (a + b)
ademTerm a b u p with ≤Dec (u + u) a | choose₂ (b ∸ suc u) (a ∸ (u + u))
... | yes _ | true = subst Raw (≤-∸-+-cancel (≤-trans p ≤SumLeft))
                        (mul (sq ((a + b) ∸ u)) (sq u))
... | _ | _ = nul

ademRhs : (a b : ℕ) → Raw (a + b)
ademRhs a b = fold≤ a add (ademTerm a b)

-- The set quotient supplies equivalence closure. Its generating edges
-- include the algebra laws, the homogeneous Adem relations and contexts.
data Edge : {n : ℕ} → Raw n → Raw n → Type where
  plusL : ∀ {n} {x y t : Raw n} → Edge x y → Edge (add x t) (add y t)
  plusR : ∀ {n} {x y t : Raw n} → Edge x y → Edge (add t x) (add t y)
  multL : ∀ {m n} {x y : Raw m} {t : Raw n} → Edge x y → Edge (mul x t) (mul y t)
  multR : ∀ {m n} {t : Raw m} {x y : Raw n} → Edge x y → Edge (mul t x) (mul t y)
  aAssoc : ∀ {n} (x y t : Raw n) → Edge (add x (add y t)) (add (add x y) t)
  aComm : ∀ {n} (x y : Raw n) → Edge (add x y) (add y x)
  aUnit : ∀ {n} (x : Raw n) → Edge (add nul x) x
  char2 : ∀ {n} (x : Raw n) → Edge (add x x) nul
  mAssoc : ∀ {h i j} (x : Raw h) (y : Raw i) (t : Raw j) →
    Edge (subst Raw (+-assoc h i j) (mul x (mul y t))) (mul (mul x y) t)
  unitL : ∀ {n} (x : Raw n) → Edge (mul (sq 0) x) x
  unitR : ∀ {n} (x : Raw n) → Edge (subst Raw (+-zero n) (mul x (sq 0))) x
  distL : ∀ {m n} (x : Raw m) (y t : Raw n) → Edge (mul x (add y t)) (add (mul x y) (mul x t))
  distR : ∀ {m n} (x y : Raw m) (t : Raw n) → Edge (mul (add x y) t) (add (mul x t) (mul y t))
  adem : (a b : ℕ) → 0 < a → a < b + b → Edge (mul (sq a) (sq b)) (ademRhs a b)

Op : ℕ → Type
Op n = Raw n Q./ Edge

Sq : (r : ℕ) → Op r
Sq r = Q.[ sq r ]

zeroOp : ∀ {n} → Op n
zeroOp = Q.[ nul ]

infixl 6 _+A_
infixr 7 _*A_
_+A_ : ∀ {n} → Op n → Op n → Op n
_+A_ = Q.rec2 Q.squash/ (λ x y → Q.[ add x y ])
  (λ _ _ _ p → Q.eq/ _ _ (plusL p)) (λ _ _ _ p → Q.eq/ _ _ (plusR p))

_*A_ : ∀ {m n} → Op m → Op n → Op (m + n)
_*A_ = Q.rec2 Q.squash/ (λ x y → Q.[ mul x y ])
  (λ _ _ _ p → Q.eq/ _ _ (multL p)) (λ _ _ _ p → Q.eq/ _ _ (multR p))

-- A finite sum of products of two positive-degree homogeneous elements.
data Products : ℕ → Type where
  empty : ∀ {n} → Products n
  product : ∀ {r s n} → suc r + suc s ≡ n → Op (suc r) → Op (suc s) → Products n → Products n

value : ∀ {n} → Products n → Op n
value empty = zeroOp
value (product p x y ts) = subst Op p (x *A y) +A value ts

