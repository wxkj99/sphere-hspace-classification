{-# OPTIONS --safe #-}
module Hopf.HeightAdemAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; doubleℕ; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2)
open import Hopf.DegreeLemmas using (double-as-sum)
open import Hopf.HeightInductionPairing
open import Hopf.HeightAdemParity
import Hopf.SquareOneParity as C

sum : ℕ → (ℕ → V) → V
sum n f = fold≤ n _+v_ (λ u _ → f u)

sum-cong : ∀ n (f g : ℕ → V) → (∀ u → u ≤ n → f u ≡ g u) → sum n f ≡ sum n g
sum-cong zero f g p = p 0 ≤-refl
sum-cong (suc n) f g p = cong₂ _+v_ (sum-cong n f g (λ u h → p u (≤-suc h))) (p (suc n) ≤-refl)

sum-zero : ∀ n (f : ℕ → V) → (∀ u → u ≤ n → f u ≡ zv) → sum n f ≡ zv
sum-zero zero f p = p 0 ≤-refl
sum-zero (suc n) f p = cong₂ _+v_ (sum-zero n f (λ u h → p u (≤-suc h))) (p (suc n) ≤-refl)

right-zero : (v : V) → v +v zv ≡ v
right-zero v = funExt λ k → ⊕-identityʳ (v k)

scale-zero : (bit : Bool) → scale bit zv ≡ zv
scale-zero false = refl
scale-zero true = refl

sum-even : ∀ n (f : ℕ → V) → (∀ u → f (suc (doubleℕ u)) ≡ zv)
  → sum (doubleℕ n) f ≡ sum n (λ u → f (doubleℕ u))
sum-even zero f off = refl
sum-even (suc n) f off = cong (λ v → v +v f (doubleℕ (suc n)))
  (cong₂ _+v_ (sum-even n f off) (off n) ∙ right-zero (sum n (λ u → f (doubleℕ u))))

private
  eq-double : ∀ a b → eqb (doubleℕ a) (doubleℕ b) ≡ eqb a b
  eq-double a b with discreteℕ a b | discreteℕ (doubleℕ a) (doubleℕ b)
  ... | yes p | yes q = refl
  ... | no ne | no neq = refl
  ... | yes p | no neq = E.rec (neq (cong doubleℕ p))
  ... | no ne | yes q = E.rec (ne (double-injective a b q))

  eq-odd-even : ∀ a b → eqb (suc (doubleℕ a)) (doubleℕ b) ≡ false
  eq-odd-even a b with discreteℕ (suc (doubleℕ a)) (doubleℕ b)
  ... | no _ = refl
  ... | yes p = E.rec (double-not-odd b a (sym p))

module AtHeight (j : ℕ) where
  module L = At j
  module U = At (suc j)
  sqL sqU : ℕ → V → V
  sqL = λ n → L.run (sq n)
  sqU = λ n → U.run (sq n)

  run-cast : ∀ {n m} (p : n ≡ m) (x : Raw n) (v : V) → L.run (subst Raw p x) v ≡ L.run x v
  run-cast {n} = J (λ m p → (x : Raw n) (v : V) → L.run (subst Raw p x) v ≡ L.run x v)
    (λ x v → cong (λ t → L.run t v) (substRefl {B = Raw} x))

  square-zero : ∀ n → sqL n zv ≡ zv
  square-zero zero = refl
  square-zero (suc n) = refl

  term : ∀ a b u p v → L.run (ademTerm a b u p) v
    ≡ scale (C.c a b u) (sqL ((a + b) ∸ u) (sqL u v))
  term a b u p v with ≤Dec (u + u) a | choose₂ (b ∸ suc u) (a ∸ (u + u))
  ... | no _ | _ = refl
  ... | yes _ | false = refl
  ... | yes _ | true = run-cast (≤-∸-+-cancel (≤-trans p ≤SumLeft))
    (mul (sq ((a + b) ∸ u)) (sq u)) v

  row : ∀ a b v → L.run (ademRhs a b) v
    ≡ sum a (λ u → scale (C.c a b u) (sqL ((a + b) ∸ u) (sqL u v)))
  row a b v = go a (ademTerm a b) (λ u p → term a b u p v)
    where
    f = λ u → scale (C.c a b u) (sqL ((a + b) ∸ u) (sqL u v))
    go : ∀ n (g : (u : ℕ) → u ≤ n → Raw (a + b))
      → (∀ u p → L.run (g u p) v ≡ f u)
      → L.run (fold≤ n add g) v ≡ sum n f
    go zero g p = p 0 ≤-refl
    go (suc n) g p = cong₂ _+v_
      (go n (λ u le → g u (≤-suc le)) (λ u le → p u (≤-suc le))) (p (suc n) ≤-refl)

  private
    h-path : U.h ≡ doubleℕ L.h
    h-path = sym (double-as-sum (pow2 j))
    h₂-path : U.h₂ ≡ doubleℕ L.h₂
    h₂-path = cong₂ _+_ h-path h-path ∙ double-add L.h L.h
    h₃-path : U.h₃ ≡ doubleℕ L.h₃
    h₃-path = cong₂ _+_ h-path h₂-path ∙ double-add L.h L.h₂

  column-even : ∀ n k l → U.column (doubleℕ n) k l ≡ L.column n k l
  column-even n oo oo = refl
  column-even n oo xo = cong (eqb (doubleℕ n)) h-path ∙ eq-double n L.h
  column-even n oo oi = cong (eqb (doubleℕ n)) h-path ∙ eq-double n L.h
  column-even n oo xi = cong (eqb (doubleℕ n)) h₂-path ∙ eq-double n L.h₂
  column-even n oo ot = refl
  column-even n oo xt = refl
  column-even n xo oo = refl
  column-even n xo xo = refl
  column-even n xo oi = refl
  column-even n xo xi = cong (eqb (doubleℕ n)) h-path ∙ eq-double n L.h
  column-even n xo ot = refl
  column-even n xo xt = refl
  column-even n oi oo = refl
  column-even n oi xo = refl
  column-even n oi oi = refl
  column-even n oi xi = cong (eqb (doubleℕ n)) h-path ∙ eq-double n L.h
  column-even n oi ot = cong (eqb (doubleℕ n)) h₂-path ∙ eq-double n L.h₂
  column-even n oi xt = cong (eqb (doubleℕ n)) h₃-path ∙ eq-double n L.h₃
  column-even n xi oo = refl
  column-even n xi xo = refl
  column-even n xi oi = refl
  column-even n xi xi = refl
  column-even n xi ot = refl
  column-even n xi xt = cong (eqb (doubleℕ n)) h₂-path ∙ eq-double n L.h₂
  column-even n ot oo = refl
  column-even n ot xo = refl
  column-even n ot oi = refl
  column-even n ot xi = refl
  column-even n ot ot = refl
  column-even n ot xt = cong (eqb (doubleℕ n)) h-path ∙ eq-double n L.h
  column-even n xt oo = refl
  column-even n xt xo = refl
  column-even n xt oi = refl
  column-even n xt xi = refl
  column-even n xt ot = refl
  column-even n xt xt = refl

  column-odd : ∀ n k l → U.column (suc (doubleℕ n)) k l ≡ false
  column-odd n oo oo = refl
  column-odd n oo xo = cong (eqb (suc (doubleℕ n))) h-path ∙ eq-odd-even n L.h
  column-odd n oo oi = cong (eqb (suc (doubleℕ n))) h-path ∙ eq-odd-even n L.h
  column-odd n oo xi = cong (eqb (suc (doubleℕ n))) h₂-path ∙ eq-odd-even n L.h₂
  column-odd n oo ot = refl
  column-odd n oo xt = refl
  column-odd n xo oo = refl
  column-odd n xo xo = refl
  column-odd n xo oi = refl
  column-odd n xo xi = cong (eqb (suc (doubleℕ n))) h-path ∙ eq-odd-even n L.h
  column-odd n xo ot = refl
  column-odd n xo xt = refl
  column-odd n oi oo = refl
  column-odd n oi xo = refl
  column-odd n oi oi = refl
  column-odd n oi xi = cong (eqb (suc (doubleℕ n))) h-path ∙ eq-odd-even n L.h
  column-odd n oi ot = cong (eqb (suc (doubleℕ n))) h₂-path ∙ eq-odd-even n L.h₂
  column-odd n oi xt = cong (eqb (suc (doubleℕ n))) h₃-path ∙ eq-odd-even n L.h₃
  column-odd n xi oo = refl
  column-odd n xi xo = refl
  column-odd n xi oi = refl
  column-odd n xi xi = refl
  column-odd n xi ot = refl
  column-odd n xi xt = cong (eqb (suc (doubleℕ n))) h₂-path ∙ eq-odd-even n L.h₂
  column-odd n ot oo = refl
  column-odd n ot xo = refl
  column-odd n ot oi = refl
  column-odd n ot xi = refl
  column-odd n ot ot = refl
  column-odd n ot xt = cong (eqb (suc (doubleℕ n))) h-path ∙ eq-odd-even n L.h
  column-odd n xt oo = refl
  column-odd n xt xo = refl
  column-odd n xt oi = refl
  column-odd n xt xi = refl
  column-odd n xt ot = refl
  column-odd n xt xt = refl

  square-even : ∀ n v → sqU (doubleℕ n) v ≡ sqL n v
  square-even zero v = refl
  square-even (suc n) v = cong (λ col → extend col v)
    (funExt λ k → funExt (column-even (suc n) k))

  square-odd : ∀ n v → sqU (suc (doubleℕ n)) v ≡ zv
  square-odd n v = cong (λ col → extend col v)
    (funExt λ k → funExt (column-odd n k))
    ∙ cong sum6 (funExt λ k → scale-zero (v k))
