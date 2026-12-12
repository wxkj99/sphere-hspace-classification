{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialDerivativeMonomial where

open import Cubical.Foundations.Prelude hiding (lower)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; injSuc; znots)
open import Cubical.Data.Bool using (Bool; false; true; not; _and_; if_then_else_; and-identityʳ; and-zeroʳ)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as Empty
import Hopf.PolynomialGradientParity as Gradient
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialDerivative as Derivative
open Derivative using (bump)

lower : ∀ {N} → Fin N → V.Vec ℕ N → V.Vec ℕ N
lower fz (x V.∷ xs) = predℕ x V.∷ xs
lower (fs i) (x V.∷ xs) = x V.∷ lower i xs

lookup-bump : ∀ {N} (i : Fin N) (v : V.Vec ℕ N) → V.lookup i (bump i v) ≡ suc (V.lookup i v)
lookup-bump fz (x V.∷ xs) = refl
lookup-bump (fs i) (x V.∷ xs) = lookup-bump i xs

lookup-lower : ∀ {N} (i : Fin N) (v : V.Vec ℕ N) → V.lookup i (lower i v) ≡ predℕ (V.lookup i v)
lookup-lower fz (x V.∷ xs) = refl
lookup-lower (fs i) (x V.∷ xs) = lookup-lower i xs

bump-lower : ∀ {N} (i : Fin N) (v : V.Vec ℕ N) k → V.lookup i v ≡ suc k → bump i (lower i v) ≡ v
bump-lower fz (zero V.∷ xs) k eq = Empty.rec (znots eq)
bump-lower fz (suc x V.∷ xs) k eq = refl
bump-lower (fs i) (x V.∷ xs) k eq = cong (x V.∷_) (bump-lower i xs k eq)

bump-injective : ∀ {N} (i : Fin N) (u v : V.Vec ℕ N) → bump i u ≡ bump i v → u ≡ v
bump-injective fz (x V.∷ xs) (y V.∷ ys) eq = cong₂ V._∷_ (injSuc (cong V.head eq)) (cong V.tail eq)
bump-injective (fs i) (x V.∷ xs) (y V.∷ ys) eq = cong₂ V._∷_ (cong V.head eq)
  (bump-injective i xs ys (cong V.tail eq))

bit-suc : ∀ n → Gradient.bit (suc n) ≡ not (Gradient.bit n)
bit-suc zero = refl
bit-suc 1 = refl
bit-suc (suc (suc n)) = bit-suc n

private
  choose-zero : ∀ b → (if b then false else false) ≡ false
  choose-zero false = refl
  choose-zero true = refl
  choose-one : ∀ b → (if b then false else true) ≡ not b
  choose-one false = refl
  choose-one true = refl

module At (N : ℕ) where
  open Polynomial.At N
  module C = Coefficients.At N
  module D = Derivative.At N

  scale : Bool → P → P
  scale false p = z
  scale true p = p

  scale-coefficient : ∀ b p v → C.coefficient (scale b p) v ≡ b and C.coefficient p v
  scale-coefficient false p v = refl
  scale-coefficient true p v = refl

  monomial-partial : Fin N → Mon → P
  monomial-partial i u = scale (Gradient.bit (V.lookup i u)) (monomial (lower i u))

  private
    absent : (i : Fin N) (u v : Mon) → V.lookup i u ≡ 0 → ¬ (u ≡ bump i v)
    absent i u v gone eq = znots (sym gone ∙ cong (V.lookup i) eq ∙ lookup-bump i v)

    zero-exponent : ∀ i u → V.lookup i u ≡ 0
      → ∀ v → C.coefficient (D.derivative i (monomial u)) v ≡ C.coefficient (monomial-partial i u) v
    zero-exponent i u gone v = D.coefficient-shift i (monomial u) v
      ∙ cong (λ c → if Gradient.bit (V.lookup i v) then false else c)
          (C.B.delta-apart u (bump i v) (absent i u v gone))
      ∙ choose-zero (Gradient.bit (V.lookup i v))
      ∙ sym (scale-coefficient (Gradient.bit (V.lookup i u)) (monomial (lower i u)) v
        ∙ cong (_and C.B.delta (lower i u) v) (cong Gradient.bit gone))

    at-lower : ∀ i u k → V.lookup i u ≡ suc k
      → C.coefficient (D.derivative i (monomial u)) (lower i u)
        ≡ C.coefficient (monomial-partial i u) (lower i u)
    at-lower i u k eq = D.coefficient-shift i (monomial u) (lower i u)
      ∙ cong₂ (λ b c → if b then false else c)
          (cong Gradient.bit (lookup-lower i u ∙ cong predℕ eq))
          (C.B.delta-same u (bump i (lower i u)) (sym (bump-lower i u k eq)))
      ∙ choose-one (Gradient.bit k)
      ∙ sym (scale-coefficient (Gradient.bit (V.lookup i u)) (monomial (lower i u)) (lower i u)
        ∙ cong₂ _and_ (cong Gradient.bit eq ∙ bit-suc k) (C.B.delta-same _ _ refl)
        ∙ and-identityʳ (not (Gradient.bit k)))

    away : ∀ i u k → V.lookup i u ≡ suc k → ∀ v → ¬ (lower i u ≡ v)
      → C.coefficient (D.derivative i (monomial u)) v ≡ C.coefficient (monomial-partial i u) v
    away i u k eq v apart = D.coefficient-shift i (monomial u) v
      ∙ cong (λ c → if Gradient.bit (V.lookup i v) then false else c)
          (C.B.delta-apart u (bump i v) (λ same → apart
            (bump-injective i (lower i u) v (bump-lower i u k eq ∙ same))))
      ∙ choose-zero (Gradient.bit (V.lookup i v))
      ∙ sym (scale-coefficient (Gradient.bit (V.lookup i u)) (monomial (lower i u)) v
        ∙ cong (Gradient.bit (V.lookup i u) and_) (C.B.delta-apart (lower i u) v apart)
        ∙ and-zeroʳ (Gradient.bit (V.lookup i u)))

    positive : ∀ i u k → V.lookup i u ≡ suc k
      → ∀ v → C.coefficient (D.derivative i (monomial u)) v ≡ C.coefficient (monomial-partial i u) v
    positive i u k eq v with C.discrete (lower i u) v
    ... | yes same = subst (λ v → C.coefficient (D.derivative i (monomial u)) v
        ≡ C.coefficient (monomial-partial i u) v) same (at-lower i u k eq)
    ... | no apart = away i u k eq v apart

  opaque
    on-monomial : (i : Fin N) (u : Mon) → D.derivative i (monomial u) ≡ monomial-partial i u
    on-monomial i u = C.separates (D.derivative i (monomial u)) (monomial-partial i u)
      (choose (V.lookup i u) refl)
      where
      choose : ∀ k → V.lookup i u ≡ k
        → ∀ v → C.coefficient (D.derivative i (monomial u)) v ≡ C.coefficient (monomial-partial i u) v
      choose zero eq = zero-exponent i u eq
      choose (suc k) eq = positive i u k eq
