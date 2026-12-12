{-# OPTIONS --safe #-}
module Hopf.MilnorFrobeniusRing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Hopf.Dimensions using (pow2)

private variable ℓ : Level

module At (R : CommRing ℓ) (constants : CommRingHom ℤ/2CommRing R) where
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates)
  open Exponentiation R
  module F = CommRingStr (snd ℤ/2CommRing)
  open IsCommRingHom (snd constants)

  two-zero : 1r + 1r ≡ 0r
  two-zero = sym (cong₂ _+_ pres1 pres1) ∙ sym (pres+ F.1r F.1r) ∙ pres0

  double : ∀ x → x + x ≡ 0r
  double x = cong₂ _+_ (sym (·IdL x)) (sym (·IdL x))
    ∙ sym (·DistL+ 1r 1r x) ∙ cong (_· x) two-zero ∙ 0LeftAnnihilates x

  private
    shuffle : ∀ a b c d → (a + b) + (c + d) ≡ (a + c) + (b + d)
    shuffle a b c d = sym (+Assoc a b (c + d)) ∙ cong (a +_)
      (+Assoc b c d ∙ cong (_+ d) (+Comm b c) ∙ sym (+Assoc c b d)) ∙ +Assoc a c (b + d)

  square-add : ∀ x y → (x + y) · (x + y) ≡ (x · x) + (y · y)
  square-add x y = ·DistL+ x y (x + y)
    ∙ cong₂ _+_ (·DistR+ x x y) (·DistR+ y x y)
    ∙ cong (((x · x) + (x · y)) +_) (+Comm (y · x) (y · y))
    ∙ shuffle (x · x) (x · y) (y · y) (y · x)
    ∙ cong (((x · x) + (y · y)) +_) (cong ((x · y) +_) (·Comm y x) ∙ double (x · y))
    ∙ +IdR ((x · x) + (y · y))

  dyadic : ∀ h x y → (x + y) ^ pow2 h ≡ (x ^ pow2 h) + (y ^ pow2 h)
  dyadic zero x y = ·IdR (x + y) ∙ sym (cong₂ _+_ (·IdR x) (·IdR y))
  dyadic (suc h) x y = sym (·-of-^-is-^-of-+ (x + y) (pow2 h) (pow2 h))
    ∙ cong₂ _·_ (dyadic h x y) (dyadic h x y)
    ∙ square-add (x ^ pow2 h) (y ^ pow2 h)
    ∙ cong₂ _+_ (·-of-^-is-^-of-+ x (pow2 h) (pow2 h)) (·-of-^-is-^-of-+ y (pow2 h) (pow2 h))
