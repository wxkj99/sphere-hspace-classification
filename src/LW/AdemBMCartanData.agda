{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemBMCartanData where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; +ₕ-syntax)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohCartan using (Cartan-degree)
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemParameters
open import LW.AdemBMNatural public
open import LW.AdemBMAlgebra
open PlusBis

-- For input degree suc k, these are respectively 2+2(suc k) and 2(suc(suc k)).
-- This elementary Nat path computes without the unordered-sum construction.
step-degree : (k : ℕ) → (4 + (k + k)) ≡ (3 + (k + suc k))
step-degree k = cong (λ r → 3 + r) (sym (+-suc k k))

tvH : ∀ {ℓ} {Z : Type ℓ} (d : ℕ) (u v : H 1 Z) (h : H d Z)
  → H (suc (suc d)) Z
tvH {Z = Z} d u v h = _+ₕ_ {n = suc (suc d)} {G = ℤ/2} {A = Z}
  (raise {W = Z} (suc d) u (raise {W = Z} d v h))
  (raise {W = Z} (suc d) v (raise {W = Z} d v h))

opaque
  reindex-path : ∀ {ℓ} (A : ℕ → Type ℓ) (a b : ℕ) (p q : a ≡ b) (x : A a)
    → subst A p x ≡ subst A q x
  reindex-path A a b p q x = cong (λ r → subst A r x) (isSetℕ a b p q)

opaque
  multiply-square : ∀ {ℓ} {Z : Type ℓ} (d : ℕ) (u v : H 1 Z) (t : H 2 Z) (h : H d Z)
    → t ≡ _+ₕ_ {n = 2} {G = ℤ/2} {A = Z} (cupH 1 1 u v) (cupH 1 1 v v)
    → raise₂ d t h ≡ tvH d u v h
  multiply-square {Z = Z} d u v t h p = expand-quadratic
    (H 1 Z) (H 2 Z) (H d Z) (H (suc d) Z) (H (suc (suc d)) Z)
    (_+ₕ_ {n = 2} {G = ℤ/2} {A = Z})
    (_+ₕ_ {n = suc (suc d)} {G = ℤ/2} {A = Z})
    (cupH {Z = Z} 1 1) (raise {W = Z} d) (raise {W = Z} (suc d))
    (raise₂ {W = Z} d) (raise₂-add-left {W = Z} d) (raise-assoc {W = Z} d)
    u v t h p
