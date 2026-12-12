{-# OPTIONS --safe --lossy-unification #-}
open import Cubical.Foundations.Prelude
open import LW.AdemParameters using (ZeroOne)

module LW.StableTotal (z₁ : ZeroOne ℓ-zero) where

open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Function
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Empty as ⊥
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase
open import LW.CohKunneth
open import LW.CohCartan
open import LW.Steenrod.Base using (SqIneq)
open import LW.Steenrod.SumTemp2 using (projˣ)
open import LW.StableAlgebra
open import LW.StablePolynomial
open import LW.StableCoefficient
open import LW.StableVanishing using (vanish)
open import Sphere.NatLemmas using (+'-suc')
open PlusBis

private
  variable
    W : Type₀

opaque
  coefficient-bound : (N d : ℕ) (p q : d ≤ N) (a : H N (RP × W))
    → coefficient N d p a ≡ coefficient N d q a
  coefficient-bound N d p q a = cong (λ r → coefficient N d r a) (isProp≤ p q)

  detect-three : (a b : H 2 (RP × W))
    → coefficient 2 0 (2 , refl) a ≡ coefficient 2 0 (2 , refl) b
    → coefficient 2 1 (1 , refl) a ≡ coefficient 2 1 (1 , refl) b
    → coefficient 2 2 (0 , refl) a ≡ coefficient 2 2 (0 , refl) b
    → a ≡ b
  detect-three {W = W} a b e₀ e₁ e₂ = isoFunInjective (KunnethDegree 2 W) a b
    (funExt λ d → funExt (agree d))
    where
    agree : (d : ℕ) (p : d ≤ 2) → coefficient 2 d p a ≡ coefficient 2 d p b
    agree zero p = coefficient-bound 2 0 p (2 , refl) a ∙ e₀
      ∙ coefficient-bound 2 0 (2 , refl) p b
    agree (suc zero) p = coefficient-bound 2 1 p (1 , refl) a ∙ e₁
      ∙ coefficient-bound 2 1 (1 , refl) p b
    agree (suc (suc zero)) p = coefficient-bound 2 2 p (0 , refl) a ∙ e₂
      ∙ coefficient-bound 2 2 (0 , refl) p b
    agree (suc (suc (suc d))) p = ⊥.rec (<-irrefl (≤-trans (d , +-comm d 3) p))

  eval-linear : (a : H 1 W)
    → eval 2 ((0ₕ 0 , a) , 0ₕ 2) ≡ raise 1 u (pullH 1 snd a)
  eval-linear a =
    cong (λ h → raise 1 u h +ₕ 0ₕ 2)
      (cong (_+ₕ pullH 1 snd a) (raise-zero 0 u) ∙ lUnitₕ 1 (pullH 1 snd a))
    ∙ rUnitₕ 2 (raise 1 u (pullH 1 snd a))

  T-one : (a : H 1 W) → cupH 1 1 a a ≡ 0ₕ 2
    → T 1 a ≡ raise 1 u (pullH 1 snd a)
  T-one {W = W} a a² = detect-three (T 1 a) (eval 2 c)
    (vanish 1 0 (2 , refl) (0 , refl) a
      ∙ sym (coefficient-eval 2 0 (2 , refl) c ∙ transportRefl (0ₕ 0)))
    (coefficient-bound 2 1 (1 , refl) (SqIneq 1 0 (1 , refl)) (T 1 a)
      ∙ T-coefficient 1 0 (1 , refl) a ∙ z₁ a
      ∙ sym (coefficient-eval 2 1 (1 , refl) c ∙ transportRefl a))
    (coefficient-bound 2 2 (0 , refl) (SqIneq 1 1 ≤-refl) (T 1 a)
      ∙ T-coefficient 1 1 ≤-refl a ∙ SqH-top 1 a ∙ a²
      ∙ sym (coefficient-eval 2 2 (0 , refl) c ∙ transportRefl (0ₕ 2)))
    ∙ eval-linear a
    where
    c : Coeffsˣ 2 W
    c = (0ₕ 0 , a) , 0ₕ 2

-- The two degrees in the Cartan formula are kept explicit throughout.
total-suc-degree : (n : ℕ) → suc (suc (n +' n)) ≡ (suc n +' suc n)
total-suc-degree zero = Cartan-degree 1 zero
total-suc-degree (suc n) = Cartan-degree 1 (suc n)

opaque
  T-raise : (n : ℕ) (a : H 1 W) (b : H n W)
    → T (suc n) (raise n a b)
      ≡ subst (λ d → H d (RP × W)) (total-suc-degree n)
        (raise₂ (n +' n) (T 1 a) (T n b))
  T-raise zero = T-Cartan 1 zero
  T-raise (suc n) = T-Cartan 1 (suc n)

  coefficient-subst : (N M : ℕ) (r : N ≡ M) (d e : ℕ) (s : d ≡ e)
    (p : d ≤ N) (q : e ≤ M) (a : H N (RP × W))
    → coefficient M e q (subst (λ j → H j (RP × W)) r a)
      ≡ subst (λ j → H j W) s (coefficient N d p a)
  coefficient-subst {W = W} N = J> λ d → J> λ p q a →
    cong (coefficient N d q) (transportRefl a)
    ∙ coefficient-bound N d q p a
    ∙ sym (transportRefl (coefficient N d p a))

  square-raise : (n i : ℕ) (p : i ≤ n) (a : H 1 W)
    → cupH 1 1 a a ≡ 0ₕ 2 → (b : H n W)
    → SqH (suc n) i (≤-trans p (≤-suc ≤-refl)) (raise n a b)
      ≡ subst (λ d → H d W) (+'-suc' i n)
        (raise (i +' n) a (SqH n i p b))
  square-raise {W = W} n i p a a² b =
    sym (T-coefficient (suc n) i p' (raise n a b))
    ∙ cong (coefficient (suc n +' suc n) (i +' suc n) (SqIneq (suc n) i p'))
        (T-raise n a b
          ∙ cong (subst (λ d → H d (RP × W)) (total-suc-degree n))
              (cong (λ t → raise₂ (n +' n) t (T n b)) (T-one a a²)
                ∙ raise-assoc (n +' n) u (pullH 1 snd a) (T n b)))
    ∙ coefficient-subst (suc (suc (n +' n))) (suc n +' suc n) (total-suc-degree n)
        (suc (i +' n)) (i +' suc n) (+'-suc' i n) qp (SqIneq (suc n) i p')
        (raise (suc (n +' n)) u (raise (n +' n) (pullH 1 snd a) (T n b)))
    ∙ cong (subst (λ d → H d W) (+'-suc' i n))
        (coefficient-u-shift (n +' n) (i +' n) (SqIneq n i p) qp a (T n b)
          ∙ cong (raise (i +' n) a) (T-coefficient n i p b))
    where
    p' : i ≤ suc n
    p' = ≤-trans p (≤-suc ≤-refl)
    qp : suc (i +' n) ≤ suc (suc (n +' n))
    qp = ≤-suc (suc-≤-suc (SqIneq n i p))
