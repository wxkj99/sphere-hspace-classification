{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTotalGenerators where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Nat.Order using (_≤_)
import Cubical.Data.Vec.Base as V
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-rid)
open import Cubical.Algebra.CommRing
import Hopf.MilnorPolynomialGenerators as Generators
open import Hopf.MilnorPolynomialProfiles using (atom; atom-zero)
import Hopf.MilnorPolynomialTotalExpansion as Expansion

module At (N : ℕ) where
  open Expansion.At N public
  open CommRingStr (snd T.ring) using () renaming (_+_ to _⊞_; _·_ to _⊗_; 1r to one)

  parameter : T.P
  parameter = T.monomial (1 V.∷ V.replicate 0)

  xi-zero : xi 0 ≡ one
  xi-zero = cong (λ rs → T.monomial (0 V.∷ rs)) (atom-zero N)

  split-square : ∀ c → split c ≡ (xi c ⊗ xi c) ⊗ parameter
  split-square c = sym (cong (λ rs → T.monomial (1 V.∷ rs))
    (+n-vec-rid (atom N c +n-vec atom N c)))

  total-xi : ∀ c → c ≤ N → total (P.monomial (atom N c)) ≡ dXi c
  total-xi = E.on-atom

  total-variables : V.map total (Generators.At.variables N) ≡ E.images
  total-variables = Generators.Images.on-variables T.ring T.constants N E.images
