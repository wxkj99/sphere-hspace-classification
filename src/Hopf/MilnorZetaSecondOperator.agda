{-# OPTIONS --safe #-}
module Hopf.MilnorZetaSecondOperator where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using (_<_; ≤-trans; ≤SumLeft; ¬-<-zero)
open import Cubical.Data.Bool using (false)
open import Cubical.Algebra.CommRing
open import Hopf.Dimensions using (pow2-positive)
open import Hopf.MilnorDyadicTrajectories using (equal; equal-miss)
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorPolynomialSecondOrder as Second
import Hopf.MilnorZetaProfileTotal as Total

module At (N j : ℕ) where
  module F = Total.At N j
  module P = F.P
  module T = F.T
  module D = F.D
  module PM = CommRingStr (snd P.ring)
  module L = Second.At N P.ring

  degree : ℕ
  degree = F.h +ℕ F.h

  second : P.P → P.P
  second p = T.slice degree (D.total (F.profile p))

  cross : P.P → P.P → P.P
  cross p q = F.coefficient p PM.· F.coefficient q

  private
    positive : 0 < degree
    positive = ≤-trans (pow2-positive j) ≤SumLeft

    miss : equal degree 0 ≡ false
    miss = equal-miss degree 0
      (λ same → ¬-<-zero (subst (0 <_) same positive))

  opaque
    at-zero : second PM.0r ≡ PM.0r
    at-zero = cong (T.slice degree) (IsCommRingHom.pres0 (snd F.totalHom))
      ∙ Slice.At.slice-zero N degree

    at-one : second PM.1r ≡ PM.0r
    at-one = cong (T.slice degree)
        (IsCommRingHom.pres1 (snd F.totalHom)
          ∙ sym (IsCommRingHom.pres1 (snd T.embedHom)))
      ∙ T.slice-embed degree PM.1r ∙ cong (λ b → T.pick b PM.1r) miss

    additive : ∀ p q → second (p PM.+ q) ≡ second p PM.+ second q
    additive p q = cong (T.slice degree) (IsCommRingHom.pres+ (snd F.totalHom) p q)
      ∙ Slice.At.slice-add N degree (D.total (F.profile p)) (D.total (F.profile q))

    product : ∀ p q → second (p PM.· q)
      ≡ ((F.profile p PM.· second q) PM.+ (F.profile q PM.· second p)) PM.+ cross p q
    product = F.second-product

  laws : L.Laws F.profile cross second
  L.Laws.at-zero laws = at-zero
  L.Laws.at-one laws = at-one
  L.Laws.additive laws = additive
  L.Laws.product laws = product
