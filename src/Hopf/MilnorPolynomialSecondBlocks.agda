{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondBlocks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv using (invEq)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec.Base using (Vec)
open import Cubical.Data.Vec.OperationsNat using (_+n-vec_; +n-vec-assoc; +n-vec-comm)
open import Cubical.Data.Bool using (false; _⊕_)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.SumFin as F
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring→AbGroup; module RingTheory)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing; ℤ/2Ring)
import Cubical.Algebra.DirectSum.DirectSumHIT.Base as DS
open import Hopf.MilnorPrefixParity using (Mask; offset; join; join-code)
open import Hopf.MilnorPolynomialProfileScaling using (twiceFirst; twice-add)
import Hopf.MilnorPolynomialProfileScaling as Scaling
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialCoefficients as Coefficients
import Hopf.MilnorPolynomialParityBlocks as Blocks
open import Hopf.MilnorPolynomialParityBlock using (finiteMasks)

private
  C = fst ℤ/2CommRing
  str = snd (Ring→AbGroup ℤ/2Ring)
  module F₂ = CommRingStr (snd ℤ/2CommRing)

shifted-product : ∀ {N} m (s : Mask m N) (u v : Vec ℕ N)
  → join m (u +n-vec v) s ≡ twiceFirst m u +n-vec join m v s
shifted-product m s u v = join-code m (u +n-vec v) s
  ∙ cong (offset m s +n-vec_) (twice-add m u v)
  ∙ +n-vec-assoc (offset m s) (twiceFirst m u) (twiceFirst m v)
  ∙ cong (_+n-vec twiceFirst m v) (+n-vec-comm (offset m s) (twiceFirst m u))
  ∙ sym (+n-vec-assoc (twiceFirst m u) (offset m s) (twiceFirst m v))
  ∙ cong (twiceFirst m u +n-vec_) (sym (join-code m v s))

module At (N : ℕ) where
  open Polynomial.At N
  module Cfs = Coefficients.At N
  module B = Blocks.At N
  module S = Scaling.At N
  module R = CommRingStr (snd ring)
  module RT = RingTheory (CommRing→Ring ring)

  private
    base : Mon → C → P
    base = DS.base

  opaque
    include-multiply : ∀ m s p q → B.include m s (p ⊗ q)
      ≡ S.step m p ⊗ B.include m s q
    include-multiply m s = DS.DS-Ind-Prop.f Mon (λ _ → C) (λ _ → str)
      (λ p → ∀ q → B.include m s (p ⊗ q) ≡ S.step m p ⊗ B.include m s q)
      (λ _ → isPropΠ λ _ → setP _ _)
      (λ q → sym (RT.0LeftAnnihilates (B.include m s q)))
      (λ u a → DS.DS-Ind-Prop.f Mon (λ _ → C) (λ _ → str)
        (λ q → B.include m s (DS.base u a ⊗ q)
          ≡ S.step m (DS.base u a) ⊗ B.include m s q)
        (λ _ → setP _ _)
        (sym (RT.0RightAnnihilates (S.step m (DS.base u a))))
        (λ v b → cong (λ w → base w (a F₂.· b)) (shifted-product m s u v))
        (λ {p} {q} hp hq → cong₂ _⊞_ hp hq
          ∙ sym (R.·DistR+ (S.step m (DS.base u a)) (B.include m s p) (B.include m s q))))
      (λ {p} {q} hp hq r → cong₂ _⊞_ (hp r) (hq r)
        ∙ sym (R.·DistL+ (S.step m p) (S.step m q) (B.include m s r)))

    block-zero : ∀ m s → B.block m s z ≡ z
    block-zero m s = Cfs.zero-kernel (B.block m s z) (B.coefficient-block m s z)

    block-add : ∀ m s p q → B.block m s (p ⊞ q) ≡ B.block m s p ⊞ B.block m s q
    block-add m s p q = Cfs.separates _ _ λ v → B.coefficient-block m s (p ⊞ q) v
      ∙ sym (cong₂ _⊕_ (B.coefficient-block m s p v) (B.coefficient-block m s q v))

    block-include : ∀ m s p → B.block m s (B.include m s p) ≡ p
    block-include m s p = Cfs.separates _ _ λ v →
      B.coefficient-block m s (B.include m s p) v ∙ B.coefficient-include m s p v

    block-other : ∀ m s t → ¬ (t ≡ s) → ∀ p → B.block m s (B.include m t p) ≡ z
    block-other m s t apart p = Cfs.zero-kernel _ λ v →
      B.coefficient-block m s (B.include m t p) v ∙ B.coefficient-other m t s apart p v

    block-collect : ∀ m f s → B.block m s (B.collect m f) ≡ f s
    block-collect m f s = Cfs.separates _ _ λ v →
      B.coefficient-block m s (B.collect m f) v ∙ B.collect-read m f s v

  private
    multiply-sum : ∀ p n (f : F.Fin n → P) → p ⊗ B.sum n f ≡ B.sum n (λ i → p ⊗ f i)
    multiply-sum p zero f = RT.0RightAnnihilates p
    multiply-sum p (suc n) f = R.·DistR+ p (f F.fzero) (B.sum n (λ i → f (F.fsuc i)))
      ∙ cong (p ⊗ f F.fzero ⊞_) (multiply-sum p n (λ i → f (F.fsuc i)))

  opaque
    unfolding Blocks.At.collect
    collect-multiply : ∀ m p f → B.collect m (λ s → p ⊗ f s) ≡ S.step m p ⊗ B.collect m f
    collect-multiply m p f = cong (B.sum n) (funExt λ i → include-multiply m (mask i) p (f (mask i)))
      ∙ sym (multiply-sum (S.step m p) n (λ i → B.include m (mask i) (f (mask i))))
      where
      n : ℕ
      n = fst (finiteMasks m N)
      mask : F.Fin n → Mask m N
      mask = invEq (snd (finiteMasks m N))

  opaque
    scalar : ∀ m s p q → B.block m s (S.step m p ⊗ q) ≡ p ⊗ B.block m s q
    scalar m s p q = cong (B.block m s)
        (cong (S.step m p ⊗_) (sym (B.decomposition m q))
          ∙ sym (collect-multiply m p (λ t → B.block m t q)))
      ∙ block-collect m (λ t → p ⊗ B.block m t q) s
