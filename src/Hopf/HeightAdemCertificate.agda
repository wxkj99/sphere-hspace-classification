{-# OPTIONS --safe #-}
module Hopf.HeightAdemCertificate where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_)
open import Cubical.Data.Nat.Order
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.HeightInductionPairing
open import Hopf.HeightAdemAction
open import Hopf.HeightAdemDoubling
import Hopf.HeightInductionSupport as Support
import Hopf.SquareOneParity as C

private
  module B = At 0
  module D = AtHeight 0

  Test : ℕ → ℕ → Cell → Cell → Type
  Test a b k l = B.run (mul (sq a) (sq b)) (basis k) l
    ≡ sum a (λ u → scale (C.c a b u) (D.sqL ((a + b) ∸ u) (D.sqL u (basis k)))) l

  test11 : ∀ k l → Test 1 1 k l
  test11 oo oo = refl
  test11 oo xo = refl
  test11 oo oi = refl
  test11 oo xi = refl
  test11 oo ot = refl
  test11 oo xt = refl
  test11 xo oo = refl
  test11 xo xo = refl
  test11 xo oi = refl
  test11 xo xi = refl
  test11 xo ot = refl
  test11 xo xt = refl
  test11 oi oo = refl
  test11 oi xo = refl
  test11 oi oi = refl
  test11 oi xi = refl
  test11 oi ot = refl
  test11 oi xt = refl
  test11 xi oo = refl
  test11 xi xo = refl
  test11 xi oi = refl
  test11 xi xi = refl
  test11 xi ot = refl
  test11 xi xt = refl
  test11 ot oo = refl
  test11 ot xo = refl
  test11 ot oi = refl
  test11 ot xi = refl
  test11 ot ot = refl
  test11 ot xt = refl
  test11 xt oo = refl
  test11 xt xo = refl
  test11 xt oi = refl
  test11 xt xi = refl
  test11 xt ot = refl
  test11 xt xt = refl

  test12 : ∀ k l → Test 1 2 k l
  test12 oo oo = refl
  test12 oo xo = refl
  test12 oo oi = refl
  test12 oo xi = refl
  test12 oo ot = refl
  test12 oo xt = refl
  test12 xo oo = refl
  test12 xo xo = refl
  test12 xo oi = refl
  test12 xo xi = refl
  test12 xo ot = refl
  test12 xo xt = refl
  test12 oi oo = refl
  test12 oi xo = refl
  test12 oi oi = refl
  test12 oi xi = refl
  test12 oi ot = refl
  test12 oi xt = refl
  test12 xi oo = refl
  test12 xi xo = refl
  test12 xi oi = refl
  test12 xi xi = refl
  test12 xi ot = refl
  test12 xi xt = refl
  test12 ot oo = refl
  test12 ot xo = refl
  test12 ot oi = refl
  test12 ot xi = refl
  test12 ot ot = refl
  test12 ot xt = refl
  test12 xt oo = refl
  test12 xt xo = refl
  test12 xt oi = refl
  test12 xt xi = refl
  test12 xt ot = refl
  test12 xt xt = refl

  test13 : ∀ k l → Test 1 3 k l
  test13 oo oo = refl
  test13 oo xo = refl
  test13 oo oi = refl
  test13 oo xi = refl
  test13 oo ot = refl
  test13 oo xt = refl
  test13 xo oo = refl
  test13 xo xo = refl
  test13 xo oi = refl
  test13 xo xi = refl
  test13 xo ot = refl
  test13 xo xt = refl
  test13 oi oo = refl
  test13 oi xo = refl
  test13 oi oi = refl
  test13 oi xi = refl
  test13 oi ot = refl
  test13 oi xt = refl
  test13 xi oo = refl
  test13 xi xo = refl
  test13 xi oi = refl
  test13 xi xi = refl
  test13 xi ot = refl
  test13 xi xt = refl
  test13 ot oo = refl
  test13 ot xo = refl
  test13 ot oi = refl
  test13 ot xi = refl
  test13 ot ot = refl
  test13 ot xt = refl
  test13 xt oo = refl
  test13 xt xo = refl
  test13 xt oi = refl
  test13 xt xi = refl
  test13 xt ot = refl
  test13 xt xt = refl

  test22 : ∀ k l → Test 2 2 k l
  test22 oo oo = refl
  test22 oo xo = refl
  test22 oo oi = refl
  test22 oo xi = refl
  test22 oo ot = refl
  test22 oo xt = refl
  test22 xo oo = refl
  test22 xo xo = refl
  test22 xo oi = refl
  test22 xo xi = refl
  test22 xo ot = refl
  test22 xo xt = refl
  test22 oi oo = refl
  test22 oi xo = refl
  test22 oi oi = refl
  test22 oi xi = refl
  test22 oi ot = refl
  test22 oi xt = refl
  test22 xi oo = refl
  test22 xi xo = refl
  test22 xi oi = refl
  test22 xi xi = refl
  test22 xi ot = refl
  test22 xi xt = refl
  test22 ot oo = refl
  test22 ot xo = refl
  test22 ot oi = refl
  test22 ot xi = refl
  test22 ot ot = refl
  test22 ot xt = refl
  test22 xt oo = refl
  test22 xt xo = refl
  test22 xt oi = refl
  test22 xt xi = refl
  test22 xt ot = refl
  test22 xt xt = refl

  finish : ∀ a b k l → Test a b k l
    → B.run (mul (sq a) (sq b)) (basis k) l ≡ B.run (ademRhs a b) (basis k) l
  finish a b k l p = p ∙ sym (cong (λ v → v l) (D.row a b (basis k)))

  base : Support.Height.FiniteAdem 0
  base zero b positive range bounded k l = E.rec (¬-<-zero positive)
  base (suc a) zero positive range bounded k l = E.rec (¬-<-zero range)
  base 1 1 positive range bounded k l = finish 1 1 k l (test11 k l)
  base 1 2 positive range bounded k l = finish 1 2 k l (test12 k l)
  base 1 3 positive range bounded k l = finish 1 3 k l (test13 k l)
  base 1 (suc (suc (suc (suc b)))) positive range bounded k l =
    E.rec (<-irrefl (≤-trans (≤SumLeft {n = 5} {k = b}) bounded))
  base 2 1 positive range bounded k l = E.rec (<-irrefl range)
  base 2 2 positive range bounded k l = finish 2 2 k l (test22 k l)
  base 2 (suc (suc (suc b))) positive range bounded k l =
    E.rec (<-irrefl (≤-trans (≤SumLeft {n = 5} {k = b}) bounded))
  base (suc (suc (suc a))) 1 positive range bounded k l =
    E.rec (¬-<-zero (pred-≤-pred (pred-≤-pred range)))
  base (suc (suc (suc a))) (suc (suc b)) positive range bounded k l =
    E.rec (<-irrefl (≤-trans
      (≤-+-≤ {m = 3} {n = 3 + a} {l = 2} {k = 2 + b} ≤SumLeft ≤SumLeft) bounded))

-- Only the six-state height-zero table is enumerated. Every subsequent
-- height follows from the proved low-bit Adem identity, for all indices.
opaque
  rows : (j : ℕ) → At.AdemRows j
  rows zero = Support.Height.complete 0 base
  rows (suc j) = Double.lift-rows j (rows j)

certificate : (j : ℕ) → Support.Height.FiniteAdem j
certificate j a b positive range bounded k l = funExt⁻ (rows j a b positive range k) l
