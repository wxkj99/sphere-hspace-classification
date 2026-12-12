{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondGradientProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_; <-irrefl)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Relation.Nullary using (¬_)
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialSecondBlocks as SecondBlocks
import Hopf.MilnorPolynomialSecondGradientBase as Base
import Hopf.MilnorPolynomialSecondGradientProductTerms as Terms
import Hopf.MilnorPolynomialSecondGradientSum as Sums
import Hopf.MilnorPolynomialSecondMasks as Masks
open import Hopf.MilnorPrefixParity using (Mask)

module At (N m : ℕ) where
  open Polynomial.At N
  module G = Base.At N m
  module B = Blocks.At N
  module SB = SecondBlocks.At N
  module F = Sums.At ring

  opaque
    read : (i j : Fin N) (hi : toℕ i ≤ m) (hj : toℕ j ≤ m) (order : toℕ i < toℕ j)
      → (f g : Fin N → P)
      → B.block m (Masks.pair-label m i j hi hj order) (G.gradient f ⊗ G.gradient g)
        ≡ (f i ⊗ g j) ⊞ (f j ⊗ g i)
    read i j hi hj order f g = cong (B.block m target)
        (F.product N N (λ a → G.component a (f a)) (λ b → G.component b (g b)))
      ∙ F.map (B.block m target) (SB.block-zero m target) (SB.block-add m target) N
        (λ a → G.Sum.sum N (λ b → G.component a (f a) ⊗ G.component b (g b)))
      ∙ G.Sum.congruent N _ _ (λ a → F.map (B.block m target)
        (SB.block-zero m target) (SB.block-add m target) N
        (λ b → G.component a (f a) ⊗ G.component b (g b)))
      ∙ F.two N rows i j apart (f i ⊗ g j) (f j ⊗ g i) forward backward outside
      where
      module T = Terms.At.Pair N m i j hi hj order
      target : Mask m N
      target = Masks.pair-label m i j hi hj order
      apart : ¬ (i ≡ j)
      apart same = <-irrefl (subst (toℕ i <_) (sym (cong toℕ same)) order)
      terms : Fin N → Fin N → P
      terms a b = B.block m target (G.component a (f a) ⊗ G.component b (g b))
      rows : Fin N → P
      rows a = G.Sum.sum N (terms a)
      forward : rows i ≡ f i ⊗ g j
      forward = F.only N (terms i) j (f i ⊗ g j) (T.forward (f i) (g j))
        (λ b neq → T.miss i b (λ pair → neq (snd pair)) (λ pair → apart (fst pair)) (f i) (g b))
      backward : rows j ≡ f j ⊗ g i
      backward = F.only N (terms j) i (f j ⊗ g i) (T.backward (f j) (g i))
        (λ b neq → T.miss j b (λ pair → apart (sym (fst pair))) (λ pair → neq (snd pair)) (f j) (g b))
      outside : ∀ a → ¬ (a ≡ i) → ¬ (a ≡ j) → rows a ≡ z
      outside a ni nj = G.Sum.all-zero N (terms a)
        (λ b → T.miss a b (λ pair → ni (fst pair)) (λ pair → nj (fst pair)) (f a) (g b))
