{-# OPTIONS --safe --lossy-unification #-}
module Hopf.MilnorZetaLinearAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Nat.Order using (_≤_; _<_; ≤-refl; pred-≤-pred; ≤SumLeft)
open import Cubical.Data.FinData.Base using (Fin; toℕ; weakenFin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (toℕ<n; weakenRespToℕ)
open import Cubical.Algebra.CommRing
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorFinitePrefixSum as Prefix
import Hopf.MilnorPolynomialLinearCoordinates as Coordinates
import Hopf.MilnorPolynomialCore as Polynomial
import Hopf.MilnorPolynomialSlice as Slice
import Hopf.MilnorZetaProfileAction as Action
import Hopf.MilnorZetaProfileMap as ProfileMap
import Hopf.MilnorZetaLinearFinite as Finite
import Hopf.MilnorZetaLinearFiniteAction as FiniteAction

private
  left-weaken : ∀ {m r} (i : Fin m)
    → Prefix.left {r = r} (weakenFin i) ≡ weakenFin (Prefix.left {r = r} i)
  left-weaken fz = refl
  left-weaken (fs i) = cong fs (left-weaken i)

-- The finite dimensions are exactly the ones used by the pure closed-
-- gradient calculation.  The two statements below concern the actual
-- right-Sq action and the actual ζ-profile maps.
module At (k r : ℕ) where
  m : ℕ
  m = suc (suc k)
  module C = Coordinates.At m r
  N : ℕ
  N = C.N
  module P = Polynomial.At N
  module R = CommRingStr (snd P.ring)
  module F where
    profile : P.P → P.P
    profile = Action.At.profile N m
    coefficient : P.P → P.P
    coefficient = Action.At.coefficient N m
    weight : Fin N → P.P
    weight = Action.At.weight N m
  module O where
    profile : P.P → P.P
    profile = Action.At.profile N (suc k)
    coefficient : P.P → P.P
    coefficient = Action.At.coefficient N (suc k)
  module A where
    next : ∀ j p → Action.At.profile N j (C.S.step (suc j) p)
      ≡ Action.At.profile N (suc j) p
    next = Action.At.next N
    lower-powers : ∀ j i → i < j → ∀ p
      → Slice.At.action N (pow2 i) (Action.At.profile N j p) ≡ R.0r
    lower-powers = Action.At.lower-powers N
  module S = C.S
  open CommRingStr (snd P.ring)

  action : P.P → P.P
  action = Slice.At.action N (pow2 m)

  private
    index-bound : (i : Fin (suc m)) → toℕ (C.index i) ≤ m
    index-bound i = subst (_≤ m) (sym (Prefix.left-value i)) (pred-≤-pred (toℕ<n i))

    y-bound : (i : Fin m) → toℕ (C.yindex i) ≤ suc k
    y-bound i = subst (_≤ suc k) (sym (Prefix.left-value (weakenFin i)
      ∙ weakenRespToℕ i)) (pred-≤-pred (toℕ<n i))

    outside : (i : Fin r) → m < toℕ (Prefix.right (suc m) {r = r} i)
    outside i = subst (m <_) (sym (Prefix.right-value (suc m) i))
      (≤SumLeft {n = suc m} {k = toℕ i})

    opaque
      weight : (i : Fin (suc m)) → F.weight (C.index i) ≡ O.profile (C.e i)
      weight fz = Action.Nonempty.first-zero (m +ℕ r) (suc k) ∙ sym (Action.At.profile-unit N (suc k))
      weight (fs i) = Action.Nonempty.first-next (m +ℕ r) (suc k) (Prefix.left i) (index-bound (fs i))
        ∙ cong (λ a → O.profile (C.var a)) (sym (left-weaken {r = r} i))
  
      action-one : action 1r ≡ 0r
      action-one = Action.At.unit N m
  
      second-e : (i : Fin (suc m)) → action (O.profile (C.e i)) ≡ 0r
      second-e fz = cong action (Action.At.profile-unit N (suc k)) ∙ action-one
      second-e (fs i) = Action.At.second-low N (suc k) (C.yindex i) (y-bound i)
  
      step-low : (p : P.P) → O.coefficient (S.step m p) ≡ 0r
      step-low p = cong (Slice.At.action N (pow2 (suc k))) (A.next (suc k) p)
        ∙ A.lower-powers m (suc k) ≤-refl p


  opaque
    first : (p : P.P) → F.coefficient p
      ≡ O.profile (C.linear (λ i → C.D.derivative (C.index i) p))
    first p = Finite.At.With.first m r (ProfileMap.At.hom N (suc k)) F.profile F.weight F.coefficient
      (λ q → sym (A.next (suc k) q) ∙ sym (Action.At.hom-value N (suc k) (S.step m q)))
      (λ i → weight i ∙ sym (Action.At.hom-value N (suc k) (C.e i)))
      (λ i → Action.At.inactive N m (Prefix.right (suc m) i) (outside i))
      (Action.At.formula N m) p
      ∙ Action.At.hom-value N (suc k) (C.linear (λ i → C.D.derivative (C.index i) p))

    linear-term : (i : Fin (suc m)) (p : P.P) → action (O.profile (C.e i · S.step m p))
      ≡ O.profile (C.e i) · F.coefficient p
    linear-term i p = FiniteAction.At.Maps.term P.ring O.profile (S.step m) action F.coefficient O.coefficient
      (Action.At.second-product N (suc k))
      (λ q → cong action (A.next (suc k) q)) step-low (C.e i) (second-e i) p

    linear : (f : Fin (suc m) → P.P) → action (O.profile (C.linear f)) ≡ O.profile (C.closed-expression f)
    linear f = FiniteAction.At.Maps.linear P.ring O.profile (S.step m) action F.coefficient O.coefficient
      (suc m) C.e f (λ p → C.linear (λ i → C.D.derivative (C.index i) p))
      (Action.At.profile-sum N (suc k)) (Action.At.profile-product N (suc k))
      (Slice.At.action-zero N (pow2 m)) (Slice.At.action-add N (pow2 m)) first linear-term
