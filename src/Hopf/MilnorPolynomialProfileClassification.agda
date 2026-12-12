{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialProfileClassification where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl; ≤-suc)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorZetaProfileVariables as Variables
import Hopf.MilnorZetaProfileAnnihilation as Annihilation
import Hopf.MilnorPolynomialProfileKernel as Kernel

module At (N : ℕ) where
  open Polynomial.At N
  module A = Slice.At N
  module V = Variables.At N
  module Z = Annihilation.At N

  Low : ℕ → P → Type
  Low j p = (i : ℕ) → i < j → A.action (pow2 i) p ≡ z

  classify : ∀ j p → Low j p → Σ[ q ∈ P ] (V.profile j q ≡ p)
  classify zero p low = V.Q.toXi p , Z.initial p
  classify (suc j) p low = r , sym (cong V.Q.toZeta next-image) ∙ previous-image
    where
    previous : Σ[ q ∈ P ] (V.profile j q ≡ p)
    previous = classify j p (λ i small → low i (≤-suc small))
    q : P
    q = fst previous
    previous-image : V.profile j q ≡ p
    previous-image = snd previous
    vanishes : A.action (pow2 j) (V.profile j q) ≡ z
    vanishes = cong (A.action (pow2 j)) previous-image ∙ low j ≤-refl
    next : Σ[ r ∈ P ] (V.S.profile j q ≡ V.S.profile (suc j) r)
    next = Kernel.At.next N j q vanishes
    r : P
    r = fst next
    next-image : V.S.profile j q ≡ V.S.profile (suc j) r
    next-image = snd next

  classified-low : ∀ j p → Low j (V.profile j p)
  classified-low j p i small = Z.lower-powers j i small p
