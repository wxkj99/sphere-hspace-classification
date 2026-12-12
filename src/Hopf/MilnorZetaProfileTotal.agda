{-# OPTIONS --safe #-}
module Hopf.MilnorZetaProfileTotal where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using
  (_≤_; _<_; ≤-refl; ≤-+-≤; <≤-trans; ≤SumRight; ¬-<-zero)
open import Cubical.Data.FinData.Base using (Fin; toℕ)
open import Cubical.Data.FinData.Properties using (toℕ<n)
open import Cubical.Data.Vec.Base using (lookup)
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.CommRing
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.MilnorDyadicTrajectories using (equal; equal-miss)
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorZetaProfileVariables as Variables
open Variables using (height; height-bound; height-active)
import Hopf.MilnorZetaProfileTaylor as Taylor

private
  pow2-strict : ∀ {m n} → m < n → pow2 m < pow2 n
  pow2-strict {m} small = <≤-trans (≤-+-≤ (pow2-positive m) ≤-refl) (pow2-mono small)

module At (N j : ℕ) where
  module V = Variables.At N
  module P = V.P
  module D = V.D
  module A = V.A
  module T = Taylor.At N
  module PM = CommRingStr (snd P.ring)
  module TM = CommRingStr (snd D.T.ring)

  h : ℕ
  h = pow2 j

  profile : P.P → P.P
  profile = V.profile j
  profileHom : CommRingHom P.ring P.ring
  profileHom = V.profileHom j
  totalHom : CommRingHom P.ring D.T.ring
  totalHom = V.totalHom j

  module G = T.Extend h (pow2-positive j) totalHom profileHom

  private
    powered-taylor : ∀ m c → suc c ≤ N → T.Taylor (pow2 (m +ℕ c)) (D.total (A.powered m (suc c)))
    T.value (powered-taylor m c small) = A.powered m (suc c)
    T.remainder (powered-taylor m c small) = D.total (A.powered m c)
    T.expands (powered-taylor m c small) = A.recurrence m c small

    variable-good : ∀ i → G.Good (V.var i)
    variable-good i = T.cast (sym (cong D.total (V.generator j i)))
      (T.lower-threshold (pow2-mono (height-bound j i))
        (powered-taylor (height j i) (toℕ i) (toℕ<n i))) , sym (V.generator j i)

    variables-good : ∀ i → G.Good (lookup i P.variables)
    variables-good i = G.change (sym (V.lookup-variable i)) (variable-good i)

  full : ∀ p → G.Good p
  full = G.all variables-good

  taylor : ∀ p → T.Taylor h (D.total (profile p))
  taylor p = fst (full p)

  value : ∀ p → T.value (taylor p) ≡ profile p
  value p = snd (full p)

  coefficient : P.P → P.P
  coefficient p = T.slice h (D.total (profile p))

  weight : Fin N → P.P
  weight i = coefficient (V.var i)

  private
    positive-pick : ∀ r → 0 < r → ∀ p → T.pick (equal r 0) p ≡ PM.0r
    positive-pick r pos p = cong (λ b → T.pick b p)
      (equal-miss r 0 (λ same → ¬-<-zero (subst (0 <_) same pos)))

  opaque
    constant : ∀ p → T.slice 0 (D.total (profile p)) ≡ profile p
    constant p = T.constant-value (pow2-positive j) (taylor p) ∙ value p

    lower-zero : ∀ r → 0 < r → r < h → ∀ p → T.slice r (D.total (profile p)) ≡ PM.0r
    lower-zero r positive below p = cong (T.slice r) (T.expands (taylor p))
      ∙ Slice.At.slice-add N r (T.embed (T.value (taylor p))) (T.shift h (T.remainder (taylor p)))
      ∙ cong₂ PM._+_ (T.slice-embed r (T.value (taylor p)) ∙ positive-pick r positive (T.value (taylor p)))
        (T.slice-below r h below (T.remainder (taylor p)))
      ∙ PM.+IdL PM.0r

    coefficient-zero : coefficient PM.0r ≡ PM.0r
    coefficient-zero = cong (T.slice h) (IsCommRingHom.pres0 (snd totalHom))
      ∙ Slice.At.slice-zero N h

    coefficient-one : coefficient PM.1r ≡ PM.0r
    coefficient-one = cong (T.slice h) (IsCommRingHom.pres1 (snd totalHom)
      ∙ sym (IsCommRingHom.pres1 (snd T.embedHom)))
      ∙ T.slice-embed h PM.1r ∙ positive-pick h (pow2-positive j) PM.1r

    coefficient-add : ∀ p q → coefficient (p PM.+ q) ≡ coefficient p PM.+ coefficient q
    coefficient-add p q = cong (T.slice h) (IsCommRingHom.pres+ (snd totalHom) p q)
      ∙ Slice.At.slice-add N h (D.total (profile p)) (D.total (profile q))

    coefficient-product : ∀ p q → coefficient (p PM.· q)
      ≡ (profile p PM.· coefficient q) PM.+ (profile q PM.· coefficient p)
    coefficient-product p q = cong (T.slice h) (IsCommRingHom.pres· (snd totalHom) p q)
      ∙ T.first-product (pow2-positive j) (taylor p) (taylor q)
      ∙ cong₂ PM._+_ (cong (PM._· coefficient q) (value p)) (cong (PM._· coefficient p) (value q))

    second-product : ∀ p q
      → T.slice (h +ℕ h) (D.total (profile (p PM.· q)))
        ≡ ((profile p PM.· T.slice (h +ℕ h) (D.total (profile q)))
          PM.+ (profile q PM.· T.slice (h +ℕ h) (D.total (profile p))))
          PM.+ (coefficient p PM.· coefficient q)
    second-product p q = cong (T.slice (h +ℕ h)) (IsCommRingHom.pres· (snd totalHom) p q)
      ∙ T.second-product (pow2-positive j) (taylor p) (taylor q)
      ∙ cong (PM._+ (coefficient p PM.· coefficient q))
        (cong₂ PM._+_
          (cong (PM._· T.slice (h +ℕ h) (D.total (profile q))) (value p))
          (cong (PM._· T.slice (h +ℕ h) (D.total (profile p))) (value q)))

    weight-active : ∀ i → toℕ i ≤ j → weight i ≡ A.powered (height j i) (toℕ i)
    weight-active i small = cong (λ p → T.slice h (D.total p)) (V.generator j i)
      ∙ cong (λ r → T.slice r (D.total (A.powered (height j i) (suc (toℕ i)))))
        (cong pow2 (sym (height-active j i small)))
      ∙ A.leading (height j i) (toℕ i) (toℕ<n i)

    weight-inactive : ∀ i → j < toℕ i → weight i ≡ PM.0r
    weight-inactive i high = cong (λ p → T.slice h (D.total p)) (V.generator j i)
      ∙ A.below h (height j i) (toℕ i) (toℕ<n i) (pow2-positive j)
        (pow2-strict {m = j} {n = height j i +ℕ toℕ i}
          (<≤-trans high (≤SumRight {n = toℕ i} {k = height j i})))
