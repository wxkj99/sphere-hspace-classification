{-# OPTIONS --safe #-}
module Hopf.HeightAdemDoubling where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; doubleℕ; +-suc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Bool using (false)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.HeightInductionPairing
open import Hopf.HeightAdemParity
open import Hopf.HeightAdemAction
import Hopf.SquareOneParity as C

module Double (j : ℕ) where
  module L = At j
  module U = At (suc j)
  module D = AtHeight j
  module DU = AtHeight (suc j)
  open D using (sqL; sqU; square-even; square-odd)

  summand : (a b u : ℕ) → V → V
  summand a b u v = scale (C.c a b u) (sqU ((a + b) ∸ u) (sqU u v))

  odd-right : ∀ a b u v → summand a b (suc (doubleℕ u)) v ≡ zv
  odd-right a b u v = cong (scale (C.c a b (suc (doubleℕ u))))
    (cong (sqU ((a + b) ∸ suc (doubleℕ u))) (square-odd u v)
      ∙ DU.square-zero ((a + b) ∸ suc (doubleℕ u)))
    ∙ scale-zero (C.c a b (suc (doubleℕ u)))

  even-term : ∀ a b u → a < b + b → (v : V)
    → summand (doubleℕ a) (doubleℕ b) (doubleℕ u) v
    ≡ scale (C.c a b u) (sqL ((a + b) ∸ u) (sqL u v))
  even-term a b u range v = cong₂ scale (even-coefficient a b u range)
    (cong (sqU ((doubleℕ a + doubleℕ b) ∸ doubleℕ u)) (square-even u v)
      ∙ cong (λ n → sqU n (sqL u v)) degree
      ∙ square-even ((a + b) ∸ u) (sqL u v))
    where
    degree : (doubleℕ a + doubleℕ b) ∸ doubleℕ u ≡ doubleℕ ((a + b) ∸ u)
    degree = cong (_∸ doubleℕ u) (double-add a b) ∙ double-sub (a + b) u

  even-row : ∀ a b → a < b + b → (v : V)
    → U.run (ademRhs (doubleℕ a) (doubleℕ b)) v ≡ L.run (ademRhs a b) v
  even-row a b range v = DU.row (doubleℕ a) (doubleℕ b) v
    ∙ sum-even a (λ u → summand (doubleℕ a) (doubleℕ b) u v)
        (λ u → odd-right (doubleℕ a) (doubleℕ b) u v)
    ∙ sum-cong a _ _ (λ u bound → even-term a b u range v)
    ∙ sym (D.row a b v)

  -- At odd total degree an even right index forces an odd left square;
  -- indices beyond the total degree have zero Adem coefficient.
  odd-total-term : ∀ a b n → a + b ≡ suc (doubleℕ n)
    → ∀ u v → summand a b (doubleℕ u) v ≡ zv
  odd-total-term a b n total u v = choose (splitℕ-≤ u n)
    where
    choose : (u ≤ n) ⊎ (n < u) → summand a b (doubleℕ u) v ≡ zv
    choose (inl bound) = cong (scale (C.c a b (doubleℕ u)))
      (cong (λ d → sqU d (sqU (doubleℕ u) v))
        (cong (_∸ doubleℕ u) total ∙ odd-minus-even n u bound)
        ∙ square-odd (n ∸ u) (sqU (doubleℕ u) v))
      ∙ scale-zero (C.c a b (doubleℕ u))
    choose (inr too-large) = cong (λ bit → scale bit (sqU ((a + b) ∸ doubleℕ u) (sqU (doubleℕ u) v)))
      (C.off a b (doubleℕ u) outside)
      where
      outside : a < doubleℕ u + doubleℕ u
      outside = <≤-trans
        (≤<-trans ≤SumLeft (subst (_< doubleℕ u) (sym total) (double-mono too-large)))
        ≤SumLeft

  odd-total-row : ∀ a b n → a + b ≡ suc (doubleℕ n)
    → (v : V) → U.run (ademRhs a b) v ≡ zv
  odd-total-row a b n total v = DU.row a b v ∙ sum-zero a _ vanish
    where
    vanish : ∀ u → u ≤ a → summand a b u v ≡ zv
    vanish u bound = choose (split-parity u)
      where
      choose : (Σ[ d ∈ ℕ ] ((u ≡ doubleℕ d) ⊎ (u ≡ suc (doubleℕ d)))) → summand a b u v ≡ zv
      choose (d , inl path) = cong (λ t → summand a b t v) path ∙ odd-total-term a b n total d v
      choose (d , inr path) = cong (λ t → summand a b t v) path ∙ odd-right a b d v

  odd-odd-row : ∀ a b v → U.run (ademRhs (suc (doubleℕ a)) (suc (doubleℕ b))) v ≡ zv
  odd-odd-row a b v = DU.row (suc (doubleℕ a)) (suc (doubleℕ b)) v ∙ sum-zero (suc (doubleℕ a)) _ vanish
    where
    vanish : ∀ u → u ≤ suc (doubleℕ a)
      → summand (suc (doubleℕ a)) (suc (doubleℕ b)) u v ≡ zv
    vanish u bound = choose (split-parity u)
      where
      choose : (Σ[ d ∈ ℕ ] ((u ≡ doubleℕ d) ⊎ (u ≡ suc (doubleℕ d))))
        → summand (suc (doubleℕ a)) (suc (doubleℕ b)) u v ≡ zv
      choose (d , inl path) = cong (λ t → summand (suc (doubleℕ a)) (suc (doubleℕ b)) t v) path
        ∙ cong (λ bit → scale bit
          (sqU ((suc (doubleℕ a) + suc (doubleℕ b)) ∸ doubleℕ d) (sqU (doubleℕ d) v)))
          (odd-coefficient a b d)
      choose (d , inr path) = cong (λ t → summand (suc (doubleℕ a)) (suc (doubleℕ b)) t v) path
        ∙ odd-right (suc (doubleℕ a)) (suc (doubleℕ b)) d v

  private
    Goal : ℕ → ℕ → Type
    Goal a b = 0 < a → a < b + b → (k : Cell)
      → U.run (mul (sq a) (sq b)) (basis k) ≡ U.run (ademRhs a b) (basis k)

    both-even : L.AdemRows → ∀ a b → Goal (doubleℕ a) (doubleℕ b)
    both-even rows a b positive range k =
      cong (sqU (doubleℕ a)) (square-even b (basis k))
      ∙ square-even a (sqL b (basis k))
      ∙ rows a b (double-reflects-lt positive) half-range k
      ∙ sym (even-row a b half-range (basis k))
      where
      half-range : a < b + b
      half-range = double-reflects-lt (subst (doubleℕ a <_) (double-add b b) range)

    even-odd : ∀ a b → Goal (doubleℕ a) (suc (doubleℕ b))
    even-odd a b positive range k =
      cong (sqU (doubleℕ a)) (square-odd b (basis k)) ∙ DU.square-zero (doubleℕ a)
      ∙ sym (odd-total-row (doubleℕ a) (suc (doubleℕ b)) (a + b)
          (+-suc (doubleℕ a) (doubleℕ b) ∙ cong suc (double-add a b)) (basis k))

    odd-even : ∀ a b → Goal (suc (doubleℕ a)) (doubleℕ b)
    odd-even a b positive range k = square-odd a (sqU (doubleℕ b) (basis k))
      ∙ sym (odd-total-row (suc (doubleℕ a)) (doubleℕ b) (a + b)
        (cong suc (double-add a b)) (basis k))

    both-odd : ∀ a b → Goal (suc (doubleℕ a)) (suc (doubleℕ b))
    both-odd a b positive range k = square-odd a (sqU (suc (doubleℕ b)) (basis k))
      ∙ sym (odd-odd-row a b (basis k))

  lift-rows : L.AdemRows → U.AdemRows
  lift-rows rows a b with split-parity a | split-parity b
  ... | x , inl p | y , inl q = subst2 Goal (sym p) (sym q) (both-even rows x y)
  ... | x , inl p | y , inr q = subst2 Goal (sym p) (sym q) (even-odd x y)
  ... | x , inr p | y , inl q = subst2 Goal (sym p) (sym q) (odd-even x y)
  ... | x , inr p | y , inr q = subst2 Goal (sym p) (sym q) (both-odd x y)
