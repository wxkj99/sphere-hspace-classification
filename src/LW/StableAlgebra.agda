{-# OPTIONS --safe --lossy-unification #-}
module LW.StableAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ ; assocₕ ; commₕ)
open import Cubical.Cohomology.EilenbergMacLane.CupProduct using
  (distrL⌣ ; distrR⌣ ; assoc⌣ ; comm⌣ℤ/2 ; ⌣-0ₕ ; 0ₕ-⌣)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import LW.CohBase
open PlusBis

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

-- Splitting the residual degree removes the non-definitional 1 +' n = suc n.
raise : (n : ℕ) → H 1 W → H n W → H (suc n) W
raise zero = cupH 1 zero
raise (suc n) = cupH 1 (suc n)

raise₂ : (n : ℕ) → H 2 W → H n W → H (suc (suc n)) W
raise₂ zero = cupH 2 zero
raise₂ (suc n) = cupH 2 (suc n)

opaque
  raise-zero : (n : ℕ) (u : H 1 W) → raise n u (0ₕ n) ≡ 0ₕ (suc n)
  raise-zero zero u = ⌣-0ₕ {G'' = ℤ/2Ring} 1 zero u
  raise-zero (suc n) u = ⌣-0ₕ {G'' = ℤ/2Ring} 1 (suc n) u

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

  pull-zero : (n : ℕ) (f : Z → W) → pullH n f (0ₕ n) ≡ 0ₕ n
  pull-zero n f = refl

  pull-cup : (n m : ℕ) (f : Z → W) (a : H n W) (b : H m W)
    → pullH (n +' m) f (cupH n m a b)
      ≡ cupH n m (pullH n f a) (pullH m f b)
  pull-cup n m f = ST.elim2 (λ _ _ → isSetPathImplicit) λ _ _ → refl

  pull-raise : (n : ℕ) (f : Z → W) (u : H 1 W) (a : H n W)
    → pullH (suc n) f (raise n u a) ≡ raise n (pullH 1 f u) (pullH n f a)
  pull-raise zero = pull-cup 1 zero
  pull-raise (suc n) = pull-cup 1 (suc n)

  pull-compose : (n : ℕ) {V : Type ℓ} {W : Type ℓ'} {Z : Type ℓ}
    (f : W → V) (g : Z → W) (a : H n V)
    → pullH n g (pullH n f a) ≡ pullH n (λ z → f (g z)) a
  pull-compose n f g = ST.elim (λ _ → isSetPathImplicit) λ _ → refl
