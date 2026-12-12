{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSubstitution where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; replicate; map)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup; module RingTheory)
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
open import Cubical.Algebra.CommRing.Polynomials.MultivariatePoly using (Poly; PolyCommRing)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS

private
  variable ℓ ℓ' : Level
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module Product (R : CommRing ℓ) where
  open CommRingStr (snd R)
  open Exponentiation R

  value : ∀ {N} → Vec (fst R) N → Vec ℕ N → fst R
  value [] [] = 1r
  value (x ∷ xs) (r ∷ rs) = (x ^ r) · value xs rs

  shuffle : ∀ a b c d → (a · b) · (c · d) ≡ (a · c) · (b · d)
  shuffle a b c d = sym (·Assoc a b (c · d)) ∙ cong (a ·_)
    (·Assoc b c d ∙ cong (_· d) (·Comm b c) ∙ sym (·Assoc c b d)) ∙ ·Assoc a c (b · d)

  zero-value : ∀ {N} (xs : Vec (fst R) N) → value xs (replicate 0) ≡ 1r
  zero-value [] = refl
  zero-value (x ∷ xs) = ·IdL (value xs (replicate 0)) ∙ zero-value xs

  add : ∀ {N} (xs : Vec (fst R) N) (rs ss : Vec ℕ N)
    → value xs (rs +n-vec ss) ≡ value xs rs · value xs ss
  add [] [] [] = sym (·IdL 1r)
  add (x ∷ xs) (r ∷ rs) (s ∷ ss) = cong₂ _·_
    (sym (·-of-^-is-^-of-+ x r s)) (add xs rs ss)
    ∙ shuffle (x ^ r) (x ^ s) (value xs rs) (value xs ss)

module Evaluate (R : CommRing ℓ) (constants : CommRingHom ℤ/2CommRing R)
  (N : ℕ) (images : Vec (fst R) N) where
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates; 0RightAnnihilates)
  open IsCommRingHom (snd constants)
  module M = Product R
  module S = CommRingStr (snd (PolyCommRing ℤ/2CommRing N))
  c = fst constants

  evaluate : Poly ℤ/2CommRing N → fst R
  evaluate = DS.DS-Rec-Set.f (Vec ℕ N) (λ _ → C) (λ _ → str) (fst R) is-set 0r
    (λ rs a → c a · M.value images rs) _+_ +Assoc +IdR +Comm
    (λ rs → cong (_· M.value images rs) pres0 ∙ 0LeftAnnihilates (M.value images rs))
    (λ rs a b → sym (·DistL+ (c a) (c b) (M.value images rs))
      ∙ cong (_· M.value images rs) (sym (pres+ a b)))

  one : evaluate S.1r ≡ 1r
  one = cong₂ _·_ pres1 (M.zero-value images) ∙ ·IdL 1r

  opaque
    product : ∀ p q → evaluate (p S.· q) ≡ evaluate p · evaluate q
    product = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → ∀ q → evaluate (p S.· q) ≡ evaluate p · evaluate q)
      (λ _ → isPropΠ λ _ → is-set _ _)
      (λ q → sym (0LeftAnnihilates (evaluate q)))
      (λ rs a → DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
        (λ q → evaluate (DS.base rs a S.· q) ≡ evaluate (DS.base rs a) · evaluate q)
        (λ _ → is-set _ _)
        (sym (0RightAnnihilates (c a · M.value images rs)))
        (λ ss b → cong₂ _·_ (pres· a b) (M.add images rs ss)
          ∙ M.shuffle (c a) (c b) (M.value images rs) (M.value images ss))
        (λ {p} {q} hp hq → cong₂ _+_ hp hq ∙ sym (·DistR+ (c a · M.value images rs) (evaluate p) (evaluate q))))
      (λ {p} {q} hp hq r → cong₂ _+_ (hp r) (hq r) ∙ sym (·DistL+ (evaluate p) (evaluate q) (evaluate r)))

  hom : CommRingHom (PolyCommRing ℤ/2CommRing N) R
  fst hom = evaluate
  snd hom = makeIsCommRingHom one (λ p q → refl) product

module Natural {R : CommRing ℓ} {S : CommRing ℓ'}
  (constants : CommRingHom ℤ/2CommRing R) (h : CommRingHom R S) where
  open CommRingStr (snd S)
  module A = Product R
  module B = Product S
  open IsCommRingHom (snd h)
  f = fst h

  composite : CommRingHom ℤ/2CommRing S
  fst composite a = f (fst constants a)
  snd composite = makeIsCommRingHom
    (cong f (IsCommRingHom.pres1 (snd constants)) ∙ pres1)
    (λ a b → cong f (IsCommRingHom.pres+ (snd constants) a b) ∙ pres+ _ _)
    (λ a b → cong f (IsCommRingHom.pres· (snd constants) a b) ∙ pres· _ _)

  power : ∀ x n → f (Exponentiation._^_ R x n) ≡ Exponentiation._^_ S (f x) n
  power x zero = pres1
  power x (suc n) = pres· x (Exponentiation._^_ R x n) ∙ cong (f x ·_) (power x n)

  monomial : ∀ {N} (xs : Vec (fst R) N) rs → f (A.value xs rs) ≡ B.value (map f xs) rs
  monomial [] [] = pres1
  monomial (x ∷ xs) (r ∷ rs) = pres· _ _ ∙ cong₂ _·_ (power x r) (monomial xs rs)

  opaque
    evaluation : ∀ N (xs : Vec (fst R) N) p
      → f (Evaluate.evaluate R constants N xs p)
        ≡ Evaluate.evaluate S composite N (map f xs) p
    evaluation N xs = DS.DS-Ind-Prop.f (Vec ℕ N) (λ _ → C) (λ _ → str)
      (λ p → f (Evaluate.evaluate R constants N xs p) ≡ Evaluate.evaluate S composite N (map f xs) p)
      (λ _ → is-set _ _) pres0
      (λ rs a → pres· _ _ ∙ cong (f (fst constants a) ·_) (monomial xs rs))
      (λ {p} {q} hp hq → pres+ _ _ ∙ cong₂ _+_ hp hq)
