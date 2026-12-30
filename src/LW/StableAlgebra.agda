{-# OPTIONS --safe --lossy-unification #-}
module LW.StableAlgebra where

open import Topology
open import Cubical.Data.Sigma
open ST
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ ; assocₕ ; commₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using
  (distrL⌣ ; distrR⌣ ; assoc⌣ ; comm⌣ℤ/2 ; ⌣-0ₕ ; 0ₕ-⌣)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
open import LW.CohBase
open import LW.Steenrod.Base using (lineCup; line-zero)

private
  variable
    ℓ ℓ' : Level
    W : Type ℓ
    Z : Type ℓ'

opaque
  degree-loop : (A : ℕ → Type ℓ) (n : ℕ) (p : n ≡ n) (x : A n)
    → subst A p x ≡ x
  degree-loop A n p x = cong (λ p → subst A p x) (isSetℕ n n p refl)
    ∙ transportRefl x

raise : (n : ℕ) → H 1 W → H n W → H (suc n) W
raise n = ST.rec2 squash₂ λ f g → ∣ (λ w → lineCup n (f w) (g w)) ∣₂

raise₂ : (n : ℕ) → H 2 W → H n W → H (suc (suc n)) W
raise₂ zero = cupH 2 zero
raise₂ (suc n) = cupH 2 (suc n)

opaque
  raise-zero : (n : ℕ) (u : H 1 W) → raise n u (0ₕ n) ≡ 0ₕ (suc n)
  raise-zero n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → line-zero n (f w))

  raise-add : (n : ℕ) (u : H 1 W) (a b : H n W)
    → raise n u (a +ₕ b) ≡ raise n u a +ₕ raise n u b
  raise-add zero = distrL⌣ {G'' = ℤ/2Ring} 1 zero
  raise-add (suc n) = distrL⌣ {G'' = ℤ/2Ring} 1 (suc n)

  raise₂-add-left : (n : ℕ) (u v : H 2 W) (a : H n W)
    → raise₂ n (u +ₕ v) a ≡ raise₂ n u a +ₕ raise₂ n v a
  raise₂-add-left zero = distrR⌣ {G'' = ℤ/2Ring} 2 zero
  raise₂-add-left (suc n) = distrR⌣ {G'' = ℤ/2Ring} 2 (suc n)

  raise-assoc : (n : ℕ) (u v : H 1 W) (a : H n W)
    → raise₂ n (cupH 1 1 u v) a ≡ raise (suc n) u (raise n v a)
  raise-assoc {W = W} zero u v a = assoc⌣ {G'' = ℤ/2Ring} 1 1 zero u v a
    ∙ degree-loop (λ d → H d W) 2 (+'-assoc 1 1 zero) (raise 1 u (raise zero v a))
  raise-assoc {W = W} (suc n) u v a = assoc⌣ {G'' = ℤ/2Ring} 1 1 (suc n) u v a
    ∙ degree-loop (λ d → H d W) (suc (suc (suc n))) (+'-assoc 1 1 (suc n))
        (raise (suc (suc n)) u (raise (suc n) v a))

  cup11-comm : (u v : H 1 W) → cupH 1 1 u v ≡ cupH 1 1 v u
  cup11-comm {W = W} u v = comm⌣ℤ/2 1 1 u v
    ∙ degree-loop (λ d → H d W) 2 (+'-comm 1 1) (cupH 1 1 v u)

  raise-comm : (n : ℕ) (u v : H 1 W) (a : H n W)
    → raise (suc n) u (raise n v a) ≡ raise (suc n) v (raise n u a)
  raise-comm n u v a = sym (raise-assoc n u v a)
    ∙ cong (λ w → raise₂ n w a) (cup11-comm u v)
    ∙ raise-assoc n v u a

  pull-add : (n : ℕ) (f : Z → W) (a b : H n W)
    → pullH n f (a +ₕ b) ≡ pullH n f a +ₕ pullH n f b
  pull-add n f = ST.elim2 (λ _ _ → isSetPathImplicit) λ _ _ → refl

  pull-cup : (n m : ℕ) (f : Z → W) (a : H n W) (b : H m W)
    → pullH (n +' m) f (cupH n m a b)
      ≡ cupH n m (pullH n f a) (pullH m f b)
  pull-cup n m f = ST.elim2 (λ _ _ → isSetPathImplicit) λ _ _ → refl

  pull-raise : (n : ℕ) (f : Z → W) (u : H 1 W) (a : H n W)
    → pullH (suc n) f (raise n u a) ≡ raise n (pullH 1 f u) (pullH n f a)
  pull-raise n f = ST.elim2 (λ _ _ → isSetPathImplicit) λ _ _ → refl

  pull-compose : (n : ℕ) {V : Type ℓ} {W : Type ℓ'} {Z : Type ℓ}
    (f : W → V) (g : Z → W) (a : H n V)
    → pullH n g (pullH n f a) ≡ pullH n (λ z → f (g z)) a
  pull-compose n f g = ST.elim (λ _ → isSetPathImplicit) λ _ → refl

opaque
  doubleH : ∀ {ℓ} {W : Type ℓ} (n : ℕ) (y : H n W) →
    _+ₕ_ {n = n} {G = ℤ/2} y y ≡ 0ₕ n {G = ℤ/2}
  doubleH n = ST.elim (λ _ → isSetPathImplicit) λ f →
    cong ∣_∣₂ (funExt λ w → +ₖ≡id-ℤ/2 n (f w))
