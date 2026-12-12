{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveRanks where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Data.Nat using (ℕ; _·_)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Fin using (Fin)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
import Hopf.PrimaryFiber as S
import Hopf.AdemPresentation as A
open import Hopf.ActionLaws using (zeroH)
import Hopf.CriticalEvaluationCore as Core
import Hopf.DetectorSpace as Detector
import Hopf.DetectorPowers as Powers
import Hopf.LowRankSquares as Low

private
  module E = Detector.E
  euler-rank : (n : ℕ) (x : S.H (2 · n) Core.P)
    → (x ≡ zeroH (2 · n)) ⊎ (x ≡ E.ePower n)
  euler-rank n x = choose (split (E.coefficient n x))
    where
    split : (a : Fin 2) → (E.coefficientClass n a ≡ zeroH (2 · n))
      ⊎ (E.coefficientClass n a ≡ E.ePower n)
    split = ℤ/2-elim (inl (IsGroupHom.pres1 (E.evenEquiv n .snd))) (inr refl)
    choose : (E.coefficientClass n (E.coefficient n x) ≡ zeroH (2 · n))
      ⊎ (E.coefficientClass n (E.coefficient n x) ≡ E.ePower n)
      → (x ≡ zeroH (2 · n)) ⊎ (x ≡ E.ePower n)
    choose (inl p) = inl (sym (E.class-coefficient n x) ∙ p)
    choose (inr p) = inr (sym (E.class-coefficient n x) ∙ p)

  rank-by-nonzero : (n : ℕ) (u : S.H (2 · n) Core.P) → ¬ u ≡ zeroH (2 · n)
    → (x : S.H (2 · n) Core.P) → (x ≡ zeroH (2 · n)) ⊎ (x ≡ u)
  rank-by-nonzero n u nz x = choose (euler-rank n x)
    where
    identifies : (u ≡ zeroH (2 · n)) ⊎ (u ≡ E.ePower n) → u ≡ E.ePower n
    identifies (inl bad) = Empty.rec (nz bad)
    identifies (inr p) = p
    one : u ≡ E.ePower n
    one = identifies (euler-rank n u)
    choose : (x ≡ zeroH (2 · n)) ⊎ (x ≡ E.ePower n) → (x ≡ zeroH (2 · n)) ⊎ (x ≡ u)
    choose (inl p) = inl p
    choose (inr p) = inr (p ∙ sym one)

opaque
  rank-P2 : (x : S.H 2 Core.P) → (x ≡ zeroH 2) ⊎ (x ≡ Core.y)
  rank-P2 = rank-by-nonzero 1 Core.y Detector.y-nonzero
  rank-P4 : (x : S.H 4 Core.P) → (x ≡ zeroH 4) ⊎ (x ≡ Core.yPow 2)
  rank-P4 = rank-by-nonzero 2 (Core.yPow 2) (Powers.powers-nonzero 2)
  rank-P6 : (x : S.H 6 Core.P) → (x ≡ zeroH 6) ⊎ (x ≡ Core.yPow 3)
  rank-P6 = rank-by-nonzero 3 (Core.yPow 3) (Powers.powers-nonzero 3)

sq2-ι4 : S.H 6 (S.K 4)
sq2-ι4 = S.rho 4 2 (A.Sq 2)
sq1-ι5 : S.H 6 (S.K 5)
sq1-ι5 = S.rho 5 1 (A.Sq 1)

private
  two-equivalence : A.Op 2 ≃ S.H 6 (S.K 4)
  two-equivalence = S.rho 4 2 , S.A 4 2 (3 , refl) (1 , refl)
  one-equivalence : A.Op 1 ≃ S.H 6 (S.K 5)
  one-equivalence = S.rho 5 1 , S.A 5 1 (4 , refl) (3 , refl)

opaque
  sq2-ι4-nonzero : ¬ sq2-ι4 ≡ zeroH 6
  sq2-ι4-nonzero p = Low.Two.nonzero
    (isoFunInjective (equivToIso two-equivalence) _ _ p)
  sq1-ι5-nonzero : ¬ sq1-ι5 ≡ zeroH 6
  sq1-ι5-nonzero p = Low.One.nonzero
    (isoFunInjective (equivToIso one-equivalence) _ _ p)

  rank-K4 : (x : S.H 6 (S.K 4)) → (x ≡ zeroH 6) ⊎ (x ≡ sq2-ι4)
  rank-K4 x = choose (Low.Two.scalar a)
    where
    a : A.Op 2
    a = invEq two-equivalence x
    represents : S.rho 4 2 a ≡ x
    represents = secEq two-equivalence x
    choose : (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq 2) → (x ≡ zeroH 6) ⊎ (x ≡ sq2-ι4)
    choose (inl p) = inl (sym represents ∙ cong (S.rho 4 2) p)
    choose (inr p) = inr (sym represents ∙ cong (S.rho 4 2) p)

  rank-K5 : (x : S.H 6 (S.K 5)) → (x ≡ zeroH 6) ⊎ (x ≡ sq1-ι5)
  rank-K5 x = choose (Low.One.scalar a)
    where
    a : A.Op 1
    a = invEq one-equivalence x
    represents : S.rho 5 1 a ≡ x
    represents = secEq one-equivalence x
    choose : (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq 1) → (x ≡ zeroH 6) ⊎ (x ≡ sq1-ι5)
    choose (inl p) = inl (sym represents ∙ cong (S.rho 5 1) p)
    choose (inr p) = inr (sym represents ∙ cong (S.rho 5 1) p)
