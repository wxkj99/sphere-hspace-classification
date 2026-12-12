{-# OPTIONS --lossy-unification #-}
module Hopf.FiberBottomRecognition where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism using (isoFunInjective)
open import Cubical.Foundations.Univalence using (pathToEquiv)
open import Cubical.Data.Nat using (ℕ; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (_⊎_; inl; inr; isProp⊎)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
import Hopf.PrimaryFiber as S
import Hopf.AdemPresentation as A
import Hopf.ActionLaws as Laws
import Hopf.LowIdeal as Ideal
open import Hopf.ZerothSquare using (sq-unit)
open import Hopf.StableRecognitionUnit using (identity-nonzero)
import Hopf.LowRankSquares as Low

opaque
  unit-nonzero : ¬ (A.Sq 0 ≡ A.zeroOp)
  unit-nonzero equality = identity-nonzero
    (sym (sq-unit 1 (S.ι 1))
      ∙ cong (λ a → subst (λ n → S.H n (S.K 1)) (+-zero 1) (S.rho 1 0 a)) equality
      ∙ Laws.zero-cast (+-zero 1))

  scalar : (a : A.Op 0) → (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq 0)
  scalar a = PT.rec (isProp⊎ (Q.squash/ _ _) (Q.squash/ _ _)
    (λ zero unit → unit-nonzero (sym unit ∙ zero))) (λ x → x) (Ideal.scalar₀ a)

module At (m : ℕ) (positive : 1 ≤ m) where
  private
    value : A.Op 0 → S.H m (S.K m)
    value a = subst (λ n → S.H n (S.K m)) (+-zero m) (S.rho m 0 a)
    opaque
      detected : isEquiv value
      detected = compEquiv (S.rho m 0 , S.A m 0 positive positive)
        (pathToEquiv (cong (λ n → S.H n (S.K m)) (+-zero m))) .snd
      square-detected : 2 ≤ m → isEquiv (S.rho m 1)
      square-detected large = S.A m 1 positive large
    equivalence : A.Op 0 ≃ S.H m (S.K m)
    equivalence = value , detected
    zero-value : value A.zeroOp ≡ Laws.zeroH m
    zero-value = Laws.zero-cast (+-zero m)
    unit-value : value (A.Sq 0) ≡ S.ι m
    unit-value = sq-unit m (S.ι m)

  opaque
    rank : (x : S.H m (S.K m)) → (x ≡ Laws.zeroH m) ⊎ (x ≡ S.ι m)
    rank x = choose (scalar a)
      where
      a : A.Op 0
      a = invEq equivalence x
      represents : value a ≡ x
      represents = secEq equivalence x
      choose : (a ≡ A.zeroOp) ⊎ (a ≡ A.Sq 0)
        → (x ≡ Laws.zeroH m) ⊎ (x ≡ S.ι m)
      choose (inl z) = inl (sym represents ∙ cong value z ∙ zero-value)
      choose (inr u) = inr (sym represents ∙ cong value u ∙ unit-value)

  opaque
    nonzero : ¬ (S.ι m ≡ Laws.zeroH m)
    nonzero equality = unit-nonzero (isoFunInjective (equivToIso equivalence) _ _
      (unit-value ∙ equality ∙ sym zero-value))

  opaque
    square-one-nonzero : 2 ≤ m → ¬ (S.rho m 1 (A.Sq 1) ≡ Laws.zeroH (m + 1))
    square-one-nonzero large equality = Low.One.nonzero
      (isoFunInjective (equivToIso (S.rho m 1 , square-detected large)) _ _ equality)
