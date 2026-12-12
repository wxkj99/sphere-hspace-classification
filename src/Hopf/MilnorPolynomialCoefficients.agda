{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; discreteℕ)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Vec.Properties using (module VecPath)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; isSetBool; ⊕-assoc; ⊕-comm; ⊕-identityʳ)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.MilnorTriangularLists using (fold)
import Hopf.MilnorFiniteBoolean as Boolean
import Hopf.MilnorPolynomialCore as Polynomial

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)
  bit : C → Bool
  bit = ℤ/2-elim false true
  scalar-add : ∀ a b x → (bit a and x) ⊕ (bit b and x) ≡ bit (a F.+ b) and x
  scalar-add = ℤ/2-elim (ℤ/2-elim (λ x → refl) (λ x → refl))
    (ℤ/2-elim (λ x → ⊕-identityʳ x) (λ { false → refl ; true → refl }))
  xor-self : ∀ b → b ⊕ b ≡ false
  xor-self false = refl
  xor-self true = refl

module At (N : ℕ) where
  open Polynomial.At N
  discrete = VecPath.discreteA→discreteVecA discreteℕ N
  module B = Boolean.Coordinates Mon discrete

  read : (Mon → Bool) → P → Bool
  read f = DS.DS-Rec-Set.f Mon (λ _ → C) (λ _ → str) Bool isSetBool false
    (λ v c → bit c and f v) _⊕_ ⊕-assoc ⊕-identityʳ ⊕-comm
    (λ v → refl) (λ v a b → scalar-add a b (f v))

  coefficient : P → Mon → Bool
  coefficient p v = read (λ w → B.delta w v) p

  read-realize : ∀ f v → read f (realize v) ≡ fold f v
  read-realize f = Q.elimProp (λ v → isSetBool (read f (realize v)) (fold f v))
    (λ xs → on-list xs)
    where
    on-list : ∀ xs → read f (sumPoly xs) ≡ fold f Q.[ xs ]
    on-list [] = refl
    on-list (v ∷ xs) = cong (f v ⊕_) (on-list xs)

  coefficient-realize : ∀ v w → coefficient (realize v) w ≡ B.coefficient v w
  coefficient-realize v w = read-realize (λ x → B.delta x w) v

  monomial-same : ∀ v w → v ≡ w → coefficient (monomial v) w ≡ true
  monomial-same = B.delta-same

  opaque
    zero-kernel : ∀ p → (∀ v → coefficient p v ≡ false) → p ≡ z
    zero-kernel p gone = PT.rec (setP p z) finish (span p)
      where
      finish : (Σ[ xs ∈ List Mon ] (sumPoly xs ≡ p)) → p ≡ z
      finish (xs , same) = sym same ∙ cong realize (B.zero-kernel Q.[ xs ] λ v →
        sym (coefficient-realize Q.[ xs ] v) ∙ cong (λ q → coefficient q v) same ∙ gone v)

    double : ∀ p → p ⊞ p ≡ z
    double p = zero-kernel (p ⊞ p) λ v → xor-self (coefficient p v)

    separates : ∀ p q → (∀ v → coefficient p v ≡ coefficient q v) → p ≡ q
    separates p q same = sym (add-unit p) ∙ cong (p ⊞_) (sym (double q)) ∙ add-assoc p q q
      ∙ cong (_⊞ q) (zero-kernel (p ⊞ q) λ v → cong (_⊕ coefficient q v) (same v) ∙ xor-self (coefficient q v))
      ∙ unit-add q
