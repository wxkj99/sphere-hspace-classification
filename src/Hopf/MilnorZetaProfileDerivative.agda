{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileDerivative where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Vec.Base using (lookup)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorPolynomialDerivative as Derivative
import Hopf.MilnorPolynomialDerivativeProduct as Product
import Hopf.MilnorZetaProfileDerivativeVariables as Variables
import Hopf.MilnorZetaProfileDerivations as Derivations
import Hopf.MilnorZetaProfileSums as Sums
import Hopf.MilnorZetaProfileTotal as Total

module At (N j : ℕ) where
  module F = Total.At N j
  module P = F.P
  module D = Derivative.At N
  module V = Variables.At N
  module S = Sums.At P.ring
  module Rule = Derivations.At N P.ring
  open CommRingStr (snd P.ring)
  open RingTheory (CommRing→Ring P.ring) using (0RightAnnihilates)
  module H = IsCommRingHom (snd F.profileHom)

  gradient : P.P → P.P
  gradient p = S.sum N (λ i → F.weight i · F.profile (D.derivative i p))

  private
    rotate : ∀ a b c → a · (b · c) ≡ c · (a · b)
    rotate a b c = ·Assoc a b c ∙ ·Comm (a · b) c

    swap : ∀ a b c → a · (b · c) ≡ b · (a · c)
    swap a b c = ·Assoc a b c ∙ cong (_· c) (·Comm a b) ∙ sym (·Assoc b a c)

    gradient-zero : gradient 0r ≡ 0r
    gradient-zero = S.all-zero N _ (λ i →
      cong (F.weight i ·_) (cong F.profile (D.zero i) ∙ H.pres0) ∙ 0RightAnnihilates (F.weight i))

    gradient-one : gradient 1r ≡ 0r
    gradient-one = S.all-zero N _ (λ i →
      cong (F.weight i ·_) (cong F.profile (V.on-one i) ∙ H.pres0) ∙ 0RightAnnihilates (F.weight i))

    gradient-add : ∀ p q → gradient (p + q) ≡ gradient p + gradient q
    gradient-add p q = S.congruent N _ _ (λ i →
      cong (F.weight i ·_) (cong F.profile (D.add i p q) ∙ H.pres+ (D.derivative i p) (D.derivative i q))
      ∙ ·DistR+ (F.weight i) (F.profile (D.derivative i p)) (F.profile (D.derivative i q)))
      ∙ S.add N (λ i → F.weight i · F.profile (D.derivative i p))
        (λ i → F.weight i · F.profile (D.derivative i q))

    gradient-product : ∀ p q → gradient (p · q)
      ≡ (F.profile p · gradient q) + (F.profile q · gradient p)
    gradient-product p q = S.congruent N _ _ (λ i →
      cong (F.weight i ·_)
        (cong F.profile (Product.At.Rule.leibniz N i p q)
          ∙ H.pres+ (D.derivative i p · q) (p · D.derivative i q)
          ∙ cong₂ _+_ (H.pres· (D.derivative i p) q) (H.pres· p (D.derivative i q)))
      ∙ ·DistR+ (F.weight i) (F.profile (D.derivative i p) · F.profile q)
        (F.profile p · F.profile (D.derivative i q))
      ∙ cong₂ _+_ (rotate (F.weight i) (F.profile (D.derivative i p)) (F.profile q))
        (swap (F.weight i) (F.profile p) (F.profile (D.derivative i q))))
      ∙ S.add N (λ i → F.profile q · (F.weight i · F.profile (D.derivative i p)))
        (λ i → F.profile p · (F.weight i · F.profile (D.derivative i q)))
      ∙ cong₂ _+_
        (sym (S.multiply N (F.profile q) (λ i → F.weight i · F.profile (D.derivative i p))))
        (sym (S.multiply N (F.profile p) (λ i → F.weight i · F.profile (D.derivative i q))))
      ∙ +Comm (F.profile q · gradient p) (F.profile p · gradient q)

    gradient-variable : ∀ k → gradient (F.V.var k) ≡ F.weight k
    gradient-variable k = S.congruent N _ _ (λ i →
      cong (λ p → F.weight i · F.profile p) (V.on-variable i k))
      ∙ S.image-delta F.profileHom F.weight k

    actual-laws : Rule.Laws F.profile F.coefficient
    Rule.Laws.at-zero actual-laws = F.coefficient-zero
    Rule.Laws.at-one actual-laws = F.coefficient-one
    Rule.Laws.additive actual-laws = F.coefficient-add
    Rule.Laws.product actual-laws = F.coefficient-product

    gradient-laws : Rule.Laws F.profile gradient
    Rule.Laws.at-zero gradient-laws = gradient-zero
    Rule.Laws.at-one gradient-laws = gradient-one
    Rule.Laws.additive gradient-laws = gradient-add
    Rule.Laws.product gradient-laws = gradient-product

    on-variables : ∀ i → F.coefficient (lookup i P.variables) ≡ gradient (lookup i P.variables)
    on-variables i = cong F.coefficient (F.V.lookup-variable i)
      ∙ sym (gradient-variable i) ∙ sym (cong gradient (F.V.lookup-variable i))

  opaque
    formula : ∀ p → F.coefficient p ≡ gradient p
    formula = Rule.Compare.all F.profile F.coefficient gradient actual-laws gradient-laws on-variables
