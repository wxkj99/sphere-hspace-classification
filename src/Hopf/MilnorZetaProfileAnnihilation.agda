{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileAnnihilation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-+-≤; <≤-trans)
open import Cubical.Algebra.CommRing
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorZetaProfileTotal as Total
import Hopf.MilnorZetaProfileVariables as Variables

private
  pow2-strict : ∀ {m n} → m < n → pow2 m < pow2 n
  pow2-strict {m} small = <≤-trans (≤-+-≤ (pow2-positive m) ≤-refl) (pow2-mono small)

module At (N : ℕ) where
  module V = Variables.At N
  module P = V.P
  module Q = V.Q
  module S = V.S
  module A = Slice.At N
  open CommRingStr (snd P.ring) using (0r)

  opaque
    initial : ∀ p → V.profile 0 (Q.toXi p) ≡ p
    initial p = cong Q.toZeta (S.initial (Q.toXi p)) ∙ Q.zeta-xi p

    next : ∀ j p → V.profile j (S.step (suc j) p) ≡ V.profile (suc j) p
    next j p = cong Q.toZeta (S.next j p)

    lower-powers : ∀ j i → i < j → ∀ p → A.action (pow2 i) (V.profile j p) ≡ 0r
    lower-powers j i small p = Total.At.lower-zero N j (pow2 i) (pow2-positive i) (pow2-strict small) p
