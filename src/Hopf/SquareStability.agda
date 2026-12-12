{-# OPTIONS --safe #-}
module Hopf.SquareStability where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (Pointed₀; typ; _→∙_)
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order using (_≤_; ≤-refl; ≤-trans; ≤-suc)
open import Cubical.HITs.Susp.Base using (Susp)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Cohomology.EilenbergMacLane.Base using (0ₕ; coHom≅coHomRed)
open import Sphere.WhiteheadSquareAxioms using (suspend-class; suspend-forget)
open import Sphere.WhiteheadSquareStability using (suspend-reflects-zero)
open import Sphere.NatLemmas using (+'-suc')
open import LW.CohBase using (H; SqH)
open import LW.StableOperation using (Sq∙)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
import LW.StableStability as LW
open import Hopf.LocalSquares using (pointedSquare; pointedSquare-in-range)

-- A vanishing statement transports along the degree AND the pointed map.
-- Keeping this as a path of types avoids any identification of proofs of
-- the particular arithmetical degree path chosen by the two developments.
private
  onClass : ∀ {X : Type} m n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n → H m X → H n X
  onClass m n f = ST.map (λ z x → fst f (z x))

sqClass : ∀ {X : Type} m r → H m X → H (m + r) X
sqClass m r = onClass m (m + r) (pointedSquare r m)

private
  zero-statement : ∀ {X : Type} m r (p : r ≤ m) (x : H m X)
    → (SqH m r p x ≡ 0ₕ (r +' m) {G = ℤ/2}) ≡ (sqClass m r x ≡ 0ₕ (m + r) {G = ℤ/2})
  zero-statement {X} m r p x = moving ∙ cong (Z (m + r)) (sym (pointedSquare-in-range r m p))
    where
    e = +'≡+ r m ∙ +-comm r m
    Z : (n : ℕ) → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n → Type
    Z n f = onClass m n f x ≡ 0ₕ n {G = ℤ/2}
    moving : Z (r +' m) (Sq∙ m r p) ≡ Z (m + r) (subst (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n) e (Sq∙ m r p))
    moving i = Z (e i) (subst-filler (λ n → EM∙ ℤ/2 m →∙ EM∙ ℤ/2 n) e (Sq∙ m r p) i)

  isZeroPath : ∀ {X : Type} {a b : ℕ} (p : a ≡ b) (x : H a X) →
    (x ≡ 0ₕ a {G = ℤ/2}) ≡ (subst (λ n → H n X) p x ≡ 0ₕ b {G = ℤ/2})
  isZeroPath {X} p x i = subst-filler (λ n → H n X) p x i ≡ 0ₕ (p i) {G = ℤ/2}

-- d = suc k (in the main theorem d ≥ 2). Both appearances of the
-- Steenrod square are the extension used in the project, not an abstract Sq.
reflect-top : (k : ℕ) (Z : Pointed₀) (x : H (suc k) (typ Z)) →
  sqClass (suc (suc k)) (suc k) (suspend-class (suc k) x) ≡ 0ₕ (suc (suc k) + suc k) {G = ℤ/2} →
  sqClass (suc k) (suc k) x ≡ 0ₕ (suc k + suc k) {G = ℤ/2}
reflect-top k Z x vanishes = transport (zero-statement d d ≤-refl x)
  (suspend-reflects-zero (suc (k + k)) Z (SqH d d ≤-refl x)
    (transport (sym (isZeroPath {X = Y} degree (suspend-class (d +' d) (SqH d d ≤-refl x))))
      (sym stable ∙ vanishesLW)))
  where
  d = suc k
  Y = Susp (typ Z)
  p : d ≤ suc d
  p = ≤-trans ≤-refl (≤-suc ≤-refl)
  E = fst (coHom≅coHomRed k ℤ/2 Z)
  degree = +'-suc' d d
  vanishesLW = transport (sym (zero-statement (suc d) d p (suspend-class d x))) vanishes
  stable : SqH (suc d) d p (suspend-class d x) ≡
    subst (λ n → H n Y) degree (suspend-class (d +' d) (SqH d d ≤-refl x))
  stable = cong (SqH (suc d) d p)
    (cong (suspend-class d) (sym (retEq E x)) ∙ suspend-forget d Z (fst E x))
    ∙ LW.stable SqH-zero-deg1 d d ≤-refl Z (fst E x)
    ∙ cong (λ t → subst (λ n → H n Y) degree (suspend-class (d +' d) (SqH d d ≤-refl t))) (retEq E x)
