{-# OPTIONS --safe #-}
module Hopf.CartanCoefficientHorner where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Hopf.CartanCoefficient using (module Rows)

-- Horner semantics, independent both of EM representatives and of any
-- proposed total-square formula. U raises the RP exponent, Y does not.
module Horner {ℓ} (C D : ℕ → Type ℓ) (z : ∀ n → C n) (w : ∀ n → D n)
  (add : ∀ n → C n → C n → C n) (plus : ∀ n → D n → D n → D n)
  (Y : ∀ n → C n → C (2 + n)) (V : ∀ n → D n → D (2 + n))
  (U : ∀ n → D n → D (suc n)) (inc : ∀ n → C n → D n)
  (one : C 0) (yz : ∀ n → Y n (z n) ≡ z (2 + n))
  (lz : ∀ n (x : C n) → add n (z n) x ≡ x)
  (rz : ∀ n (x : C n) → add n x (z n) ≡ x)
  (xx : ∀ n (x : C n) → add n x x ≡ z n)
  (ql : ∀ n (x : D n) → plus n (w n) x ≡ x)
  (qr : ∀ n (x : D n) → plus n x (w n) ≡ x)
  (uz : ∀ n → U n (w n) ≡ w (suc n)) (iz : ∀ n → inc n (z n) ≡ w n)
  (iy : ∀ n a → inc _ (Y n a) ≡ V n (inc n a))
  (uv : ∀ n a → U _ (V n a) ≡ V _ (U n a))
  (va : ∀ n a b → V n (plus n a b) ≡ plus _ (V n a) (V n b)) where

  module R = Rows C z add Y one yz lz rz xx
  open R

  eval : ∀ n → Array → D n
  eval zero a = inc 0 (a 0)
  eval (suc n) a = plus _ (U n (eval n a)) (inc _ (a (suc n)))

  drop : ∀ N a → a (suc N) ≡ z (suc N) → eval (suc N) a ≡ U N (eval N a)
  drop N a p = cong (plus _ (U N (eval N a))) (cong (inc _) p ∙ iz _) ∙ qr _ _

  opaque
    eval-shift : ∀ N a → eval (2 + N) (shift a) ≡ V N (eval N a)
    eval-shift zero a = cong₂ (plus 2)
      (cong (U 1) (drop 0 (shift a) refl ∙ cong (U 0) (iz 0) ∙ uz 0) ∙ uz 1)
      (iy 0 (a 0)) ∙ ql _ _
    eval-shift (suc N) a = cong₂ (plus _)
      (cong (U _) (eval-shift N a) ∙ uv N (eval N a)) (iy _ (a (suc N))) ∙ sym (va _ _ _)

    eval-bishift : ∀ N a → R.Supported N a → eval (4 + N) (shift a) ≡ U _ (U _ (V N (eval N a)))
    eval-bishift N a h = drop (3 + N) (shift a) (shift-bound N a h _ (≤-suc ≤-refl))
      ∙ cong (U _) (drop (2 + N) (shift a) (shift-bound N a h _ ≤-refl) ∙ cong (U _) (eval-shift N a))

  -- The only linearity required by the convolution procedure.
  module Linear (linear : ∀ n a b → eval n (λ d → add d (a d) (b d)) ≡ plus n (eval n a) (eval n b)) where
    eval-step : ∀ N a → R.Supported N a → eval (4 + N) (step a) ≡
      plus _ (V _ (V N (eval N a))) (U _ (U _ (V N (eval N a))))
    eval-step N a h = linear _ (shift (shift a)) (shift a) ∙ cong₂ (plus _)
      (eval-shift (2 + N) (shift a) ∙ cong (V _) (eval-shift N a)) (eval-bishift N a h)
