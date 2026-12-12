{-# OPTIONS --safe #-}
module Hopf.CriticalHeightRows where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2)
open import Hopf.HeightCycleAlgebra using (module HeightCycle)
open import Hopf.HeightInductionAdem using (module Height)
import Hopf.HeightInductionMatrix as Matrix

private
  unit : ∀ {n} (a : Op n) → zeroOp +A a ≡ a
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aUnit a))
  cancel : ∀ {n} (a : Op n) → a +A a ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (char2 a))
  comm : ∀ {n} (a b : Op n) → a +A b ≡ b +A a
  comm = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ a b → Q.eq/ _ _ (aComm a b))
  assoc : ∀ {n} (a b c : Op n) → a +A (b +A c) ≡ (a +A b) +A c
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (aAssoc a b c))

module At (j : ℕ) (large : 2 ≤ j) (Z : NormalizedFamily) where
  module M = Matrix.At j large Z
  open Height j large using (h; c)
  open M using (h₂; Target; row; ∂)
  opaque
    row₀ : M.Row₀
    row₀ = cong (b +A_) (substRefl {B = Op} {x = suc h₂} (c *A Sq h)
      ∙ HeightCycle.composite j large)
      ∙ cong (b +A_) (comm a b)
      ∙ assoc b b a ∙ cong (_+A a) (cancel b) ∙ unit a
      ∙ sym (Height.sq1-power (suc j) (≤-suc large))
      where
      a : Op (suc h₂)
      a = Sq (suc h₂)
      b : Op (suc h₂)
      b = subst Op (+-comm h₂ 1) (Sq h₂ *A Sq 1)

    boundary-row : ∀ r le → ∂ (row r le) ≡ Sq (pow2 r) *A Sq h₂
    boundary-row = M.∂row row₀
