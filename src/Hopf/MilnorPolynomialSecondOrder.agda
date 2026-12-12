{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; lookup)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialSubstitution as Evaluation

private
  variable ℓ : Level
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)

-- A prescribed bilinear correction is allowed in the product rule.
-- This covers both the second Taylor coefficient and a mixed partial.
-- Equality on variables determines the operator on every polynomial.
module At (N : ℕ) (R : CommRing ℓ) where
  module P = Generators.At N
  module M = Evaluation.Product P.ring
  module S = CommRingStr (snd P.ring)
  open CommRingStr (snd R)
  open Exponentiation P.ring
  A = fst R

  record Laws (g : P.P → A) (cross : P.P → P.P → A) (d : P.P → A) : Type ℓ where
    field
      at-zero : d S.0r ≡ 0r
      at-one : d S.1r ≡ 0r
      additive : ∀ p q → d (p S.+ q) ≡ d p + d q
      product : ∀ p q → d (p S.· q)
        ≡ (g p · d q + g q · d p) + cross p q
  open Laws

  module Compare (g : P.P → A) (cross : P.P → P.P → A)
    (d e : P.P → A) (D : Laws g cross d) (E : Laws g cross e)
    (variables : ∀ i → d (lookup i P.variables) ≡ e (lookup i P.variables)) where

    power : ∀ n p → d p ≡ e p → d (p ^ n) ≡ e (p ^ n)
    power zero p same = at-one D ∙ sym (at-one E)
    power (suc n) p same = product D p (p ^ n)
      ∙ cong (_+ cross p (p ^ n))
        (cong₂ _+_ (cong (g p ·_) (power n p same)) (cong (g (p ^ n) ·_) same))
      ∙ sym (product E p (p ^ n))

    multiply : ∀ {n} (xs : Vec P.P n) (rs : Vec ℕ n)
      → (∀ i → d (lookup i xs) ≡ e (lookup i xs)) → d (M.value xs rs) ≡ e (M.value xs rs)
    multiply [] [] same = at-one D ∙ sym (at-one E)
    multiply (x ∷ xs) (r ∷ rs) same = product D (x ^ r) (M.value xs rs)
      ∙ cong (_+ cross (x ^ r) (M.value xs rs))
        (cong₂ _+_ (cong (g (x ^ r) ·_) (multiply xs rs (λ i → same (fs i))))
          (cong (g (M.value xs rs) ·_) (power r x (same fz))))
      ∙ sym (product E (x ^ r) (M.value xs rs))

    monomial : ∀ rs → d (P.monomial rs) ≡ e (P.monomial rs)
    monomial rs = cong d (sym (P.variables-product rs))
      ∙ multiply P.variables rs variables ∙ cong e (P.variables-product rs)

    opaque
      all : ∀ p → d p ≡ e p
      all = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
        (λ p → d p ≡ e p) (λ _ → is-set _ _)
        (at-zero D ∙ sym (at-zero E))
        (λ rs → ℤ/2-elim
          (cong d (DS.base-neutral rs) ∙ at-zero D ∙ sym (at-zero E)
            ∙ sym (cong e (DS.base-neutral rs)))
          (monomial rs))
        (λ {p} {q} hp hq → additive D p q ∙ cong₂ _+_ hp hq ∙ sym (additive E p q))
