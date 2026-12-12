{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialDualDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_; discreteℕ)
open import Cubical.Data.Nat.Order using (_≤_; _<_)
open import Cubical.Data.Bool using (false)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.AdemPresentation using (Op; Sq; _*A_)
open import Hopf.Dimensions using (pow2)
open import Hopf.RelationDefinitions using (total)
open import Hopf.RelationDual using (Dual; Kills; Primitive)
open Dual
import Hopf.MilnorPolynomialLinear as Polynomial
import Hopf.MilnorPolynomialRepresentation as Representation
import Hopf.MilnorPolynomialTotalAction as Action
import Hopf.MilnorPolynomialSeparation as Separation

-- This is the actual-Dual boundary of the polynomial calculation. The
-- polynomial primitive need not itself be homogeneous: evaluating it in
-- the required degree takes the correct homogeneous component.
module At (N : ℕ) where
  open Polynomial.At N
  open Representation.At N using (Homogeneous; homogeneous-wrong)
  open Action.At N using (action; right-law)

  evaluate-cast : ∀ {n m} (e : n ≡ m) p (a : Op n)
    → evaluate m p (subst Op e a) ≡ evaluate n p a
  evaluate-cast e p a = sym (λ i → evaluate (e i) p (transport-filler (λ t → Op (e t)) a i))

  opaque
    kills-polynomial : ∀ d (f : Dual d) p → Homogeneous d p
      → (∀ a → evaluate d p a ≡ eval f a) → ∀ i → Kills f i → action (pow2 i) p ≡ z
    kills-polynomial d f p homogeneous represents i kills = Separation.At.zero-kernel N (action (pow2 i) p) gone
      where
      choose : (n : ℕ) (a : Op n) → Dec (n + pow2 i ≡ d)
        → evaluate n (action (pow2 i) p) a ≡ false
      choose n a (yes degree) = right-law n (pow2 i) p a
        ∙ sym (evaluate-cast degree p (a *A Sq (pow2 i)))
        ∙ represents (subst Op degree (a *A Sq (pow2 i))) ∙ kills n degree a
      choose n a (no outside) = right-law n (pow2 i) p a
        ∙ homogeneous-wrong (n + pow2 i) d p homogeneous outside (a *A Sq (pow2 i))
      gone : (n : ℕ) (a : Op n) → evaluate n (action (pow2 i) p) a ≡ false
      gone n a = choose n a (discreteℕ (n + pow2 i) d)

    polynomial-kills : ∀ n p i → action (pow2 i) p ≡ z → Kills (interpretation n p) i
    polynomial-kills n p i gone d degree a = evaluate-cast degree p (a *A Sq (pow2 i))
      ∙ sym (right-law d (pow2 i) p a) ∙ cong (λ q → evaluate d q a) gone

    from-polynomial : ∀ k j d (degree : d + pow2 j ≡ total k) (f : Dual d) p q
      → (∀ a → evaluate d p a ≡ eval f a)
      → (∀ i → i < j → action (pow2 i) q ≡ z)
      → action (pow2 j) q ≡ p → Primitive k j d degree f
    from-polynomial k j d degree f p q represents lower exact = PT.∣ interpretation (total k) q ,
      (λ i small → polynomial-kills (total k) q i (lower i small)) ,
      (λ a → evaluate-cast degree q (a *A Sq (pow2 j))
        ∙ sym (right-law d (pow2 j) q a)
        ∙ cong (λ r → evaluate d r a) exact ∙ represents a) ∣₁
