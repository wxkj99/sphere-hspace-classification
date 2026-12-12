{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialResidueProduct where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Vec.Base using (Vec)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup; module RingTheory)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialParityBlock as Blocks
import Hopf.MilnorPolynomialProfileScaling as Scaling
open import Hopf.MilnorPrefixParity using (Mask; offset; join-code)
open import Hopf.MilnorPrefixMasks using (zeroMask; zero-join)
import Hopf.MilnorPolynomialReindex as Reindex

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F = CommRingStr (snd ℤ/2CommRing)

module At (N : ℕ) where
  open Polynomial.At N
  module R = CommRingStr (snd ring)
  module RT = RingTheory (CommRing→Ring ring)
  module B = Blocks.At N
  module S = Scaling.At N

  base : Vec ℕ N → C → P
  base = DS.base

  opaque
    include-product : ∀ m (s : Mask m N) p
      → B.include m s p ≡ monomial (offset m s) ⊗ S.step m p
    include-product m s = DS.DS-Ind-Prop.f Mon (λ _ → C) (λ _ → str)
      (λ p → B.include m s p ≡ monomial (offset m s) ⊗ S.step m p)
      (λ _ → setP _ _) (sym (RT.0RightAnnihilates (monomial (offset m s))))
      (λ v a → cong (λ w → base w a) (join-code m v s)
        ∙ sym (cong (base (offset m s +n-vec Scaling.twiceFirst m v)) (F.·IdL a)))
      (λ {p} {q} hp hq → cong₂ _⊞_ hp hq
        ∙ sym (R.·DistR+ (monomial (offset m s)) (S.step m p) (S.step m q)))

    include-zero : ∀ m p → B.include m (zeroMask m N) p ≡ S.step m p
    include-zero m p = cong (λ f → Reindex.Linear.map N N f p) (funExt (zero-join m))
