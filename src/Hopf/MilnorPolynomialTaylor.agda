{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialTaylor where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order using (_<_; <≤-trans; ≤SumLeft; ¬-<-zero)
open import Cubical.Algebra.CommRing
open import Hopf.MilnorDyadicTrajectories using (equal; equal-hit; equal-miss)
import Hopf.MilnorPolynomialTConstant as Constant
import Hopf.MilnorRingTaylorIdentity as Identity

module At (N : ℕ) where
  open Constant.At N public
  module I = Identity.At T.ring

  record Taylor (h : ℕ) (p : T.P) : Type where
    field
      value : P.P
      remainder : T.P
      expands : p ≡ embed value R.+ shift h remainder
  open Taylor public

  of-constant : ∀ h p → Taylor h (embed p)
  value (of-constant h p) = p
  remainder (of-constant h p) = R.0r
  expands (of-constant h p) = sym (R.+IdR (embed p))

  of-shift : ∀ h p → Taylor h (shift h p)
  value (of-shift h p) = P.z
  remainder (of-shift h p) = p
  expands (of-shift h p) = sym (R.+IdL (shift h p))

  plus : ∀ {h p q} → Taylor h p → Taylor h q → Taylor h (p R.+ q)
  value (plus p q) = value p P.⊞ value q
  remainder (plus p q) = remainder p R.+ remainder q
  expands (plus {h} p q) = cong₂ R._+_ (expands p) (expands q)
    ∙ cong₂ R._+_ (cong (embed (value p) R.+_) (shift-multiply h (remainder p)))
      (cong (embed (value q) R.+_) (shift-multiply h (remainder q)))
    ∙ I.add (embed (value p)) (remainder p) (embed (value q)) (remainder q) (powerT h)
    ∙ cong₂ R._+_ (sym (IsCommRingHom.pres+ (snd embedHom) (value p) (value q)))
      (sym (shift-multiply h (remainder p R.+ remainder q)))

  times : ∀ {h p q} → Taylor h p → Taylor h q → Taylor h (p R.· q)
  value (times p q) = value p P.⊗ value q
  remainder (times {h} p q) = (embed (value p) R.· remainder q R.+ remainder p R.· embed (value q))
    R.+ shift h (remainder p R.· remainder q)
  expands (times {h} p q) = cong₂ R._·_ (expands p) (expands q)
    ∙ cong₂ R._·_ (cong (embed (value p) R.+_) (shift-multiply h (remainder p)))
      (cong (embed (value q) R.+_) (shift-multiply h (remainder q)))
    ∙ I.multiply (embed (value p)) (remainder p) (embed (value q)) (remainder q) (powerT h)
    ∙ cong₂ R._+_ (sym (IsCommRingHom.pres· (snd embedHom) (value p) (value q)))
      (cong (powerT h R.·_) (cong
          ((embed (value p) R.· remainder q R.+ remainder p R.· embed (value q)) R.+_)
          (sym (shift-multiply h (remainder p R.· remainder q))))
        ∙ sym (shift-multiply h (remainder (times p q))))

  private
    positive-pick : ∀ r → 0 < r → ∀ p → pick (equal r 0) p ≡ P.z
    positive-pick r pos p = cong (λ b → pick b p)
      (equal-miss r 0 (λ same → ¬-<-zero (subst (0 <_) same pos)))

  opaque
    constant-value : ∀ {h p} → 0 < h → (t : Taylor h p) → slice 0 p ≡ value t
    constant-value {h} pos t = cong (slice 0) (expands t)
      ∙ cong₂ P._⊞_ (slice-embed 0 (value t) ∙ cong (λ b → pick b (value t)) (equal-hit 0))
        (slice-below 0 h pos (remainder t)) ∙ P.add-unit (value t)

    coefficient : ∀ {h p} (t : Taylor h p) r → 0 < h + r
      → slice (h + r) p ≡ slice r (remainder t)
    coefficient {h} t r pos = cong (slice (h + r)) (expands t)
      ∙ cong₂ P._⊞_ (slice-embed (h + r) (value t) ∙ positive-pick (h + r) pos (value t))
        (slice-shift h r (remainder t)) ∙ P.unit-add (slice r (remainder t))

    first : ∀ {h p} → 0 < h → (t : Taylor h p) → slice h p ≡ slice 0 (remainder t)
    first {h} {p} pos t = cong (λ r → slice r p) (sym (+-zero h))
      ∙ coefficient t 0 (subst (0 <_) (sym (+-zero h)) pos)

    first-product : ∀ {h p q} → 0 < h → (tp : Taylor h p) (tq : Taylor h q)
      → slice h (p R.· q) ≡ value tp P.⊗ slice h q P.⊞ value tq P.⊗ slice h p
    first-product {h} pos tp tq = first pos (times tp tq)
      ∙ cong₂ P._⊞_
        (cong₂ P._⊞_ (constant-multiply 0 (value tp) (remainder tq))
          (cong (slice 0) (R.·Comm (remainder tp) (embed (value tq)))
            ∙ constant-multiply 0 (value tq) (remainder tp)))
        (slice-below 0 h pos (remainder tp R.· remainder tq))
      ∙ P.add-unit _
      ∙ cong₂ P._⊞_ (cong (value tp P.⊗_) (sym (first pos tq)))
        (cong (value tq P.⊗_) (sym (first pos tp)))

    second-product : ∀ {h p q} → 0 < h → (tp : Taylor h p) (tq : Taylor h q)
      → slice (h + h) (p R.· q)
        ≡ (value tp P.⊗ slice (h + h) q P.⊞ value tq P.⊗ slice (h + h) p)
          P.⊞ (slice h p P.⊗ slice h q)
    second-product {h} pos tp tq = coefficient (times tp tq) h (<≤-trans pos ≤SumLeft)
      ∙ cong₂ P._⊞_
        (cong₂ P._⊞_ (constant-multiply h (value tp) (remainder tq))
          (cong (slice h) (R.·Comm (remainder tp) (embed (value tq)))
            ∙ constant-multiply h (value tq) (remainder tp)))
        (cong (λ r → slice r (shift h (remainder tp R.· remainder tq))) (sym (+-zero h))
          ∙ slice-shift h 0 (remainder tp R.· remainder tq) ∙ multiplicative (remainder tp) (remainder tq))
      ∙ cong₂ P._⊞_
        (cong₂ P._⊞_
          (cong (value tp P.⊗_) (sym (coefficient tq h (<≤-trans pos ≤SumLeft))))
          (cong (value tq P.⊗_) (sym (coefficient tp h (<≤-trans pos ≤SumLeft)))))
        (cong₂ P._⊗_ (sym (first pos tp)) (sym (first pos tq)))
