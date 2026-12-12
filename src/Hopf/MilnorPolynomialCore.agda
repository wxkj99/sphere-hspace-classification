{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_)
import Cubical.Data.Vec.Base as V
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly; PolyCommRing)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Cubical.HITs.SetQuotients as Q
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.StableRecognitionSums using (F₂; Move; swap; twice; under)

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  open CommRingStr (snd ℤ/2CommRing) using () renaming (1r to c1)

module At (N : ℕ) where
  Mon = V.Vec ℕ N
  P = Poly ℤ/2CommRing N
  ring = PolyCommRing ℤ/2CommRing N
  open CommRingStr (snd ring) public using () renaming
    (0r to z; 1r to one; _+_ to _⊞_; _·_ to _⊗_; is-set to setP;
     +Assoc to add-assoc; +IdR to add-unit; +IdL to unit-add; +Comm to add-comm)

  monomial : Mon → P
  monomial xs = DS.base xs c1

  sumPoly : List Mon → P
  sumPoly [] = z
  sumPoly (x ∷ xs) = monomial x ⊞ sumPoly xs

  sum-append : ∀ xs ys → sumPoly (xs ++ ys) ≡ sumPoly xs ⊞ sumPoly ys
  sum-append [] ys = sym (unit-add (sumPoly ys))
  sum-append (x ∷ xs) ys = cong (monomial x ⊞_) (sum-append xs ys)
    ∙ add-assoc (monomial x) (sumPoly xs) (sumPoly ys)

  private
    monomial-double : ∀ x → monomial x ⊞ monomial x ≡ z
    monomial-double x = DS.base-add x c1 c1 ∙ DS.base-neutral x
    sum-move : ∀ {xs ys} → Move xs ys → sumPoly xs ≡ sumPoly ys
    sum-move (swap x y xs) = add-assoc (monomial x) (monomial y) (sumPoly xs)
      ∙ cong (_⊞ sumPoly xs) (add-comm (monomial x) (monomial y))
      ∙ sym (add-assoc (monomial y) (monomial x) (sumPoly xs))
    sum-move (twice x xs) = add-assoc (monomial x) (monomial x) (sumPoly xs)
      ∙ cong (_⊞ sumPoly xs) (monomial-double x) ∙ unit-add (sumPoly xs)
    sum-move (under x p) = cong (monomial x ⊞_) (sum-move p)

  realize : F₂ Mon → P
  realize = Q.rec setP sumPoly (λ _ _ → sum-move)

  opaque
    span : ∀ p → PT.∥ Σ[ xs ∈ List Mon ] (sumPoly xs ≡ p) ∥₁
    span = DS.DS-Ind-Prop.f Mon (λ _ → C) (λ _ → str)
      (λ p → PT.∥ Σ[ xs ∈ List Mon ] (sumPoly xs ≡ p) ∥₁) (λ _ → PT.squash₁)
      PT.∣ [] , refl ∣₁
      (λ x → ℤ/2-elim PT.∣ [] , sym (DS.base-neutral x) ∣₁ PT.∣ (x ∷ []) , add-unit (monomial x) ∣₁)
      (λ {p} {q} hp hq → PT.map2 (λ { (xs , sx) (ys , sy) → (xs ++ ys) , sum-append xs ys ∙ cong₂ _⊞_ sx sy }) hp hq)

