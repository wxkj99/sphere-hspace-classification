{-# OPTIONS --safe --lossy-unification #-}
module Hopf.GeometricAdemCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open PlusBis
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H; pullH; T; cupH; SqH-top)
open import LW.AdemAlgebra
open import LW.AdemHorner using (RP; uH)
open import LW.AdemRows using (doubleH)
open import LW.SqZeroZeroth using (SqH-zero-deg1)
open import LW.StableTotal SqH-zero-deg1 using (total-suc-degree; detect-three; coefficient-bound)
open import LW.CohCartan using (T-Cartan)
open import LW.Steenrod.Base using (SqIneq)
open import LW.CohKunneth using (T-coefficient)
open import LW.StableVanishing using (vanish)
open import Hopf.CartanCoefficientExtract using (module Native)
open import Hopf.GeometricAdemExpansion using (module Total)
open import Hopf.GeometricAdemExtension

opaque
  natural : ∀ {W Z : Type} n (f : Z → W) (a : H n W)
    → T n (pullH n f a) ≡ pullH (n +' n) (λ z → fst z , f (snd z)) (T n a)
  natural n f = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  T-raise : ∀ {W : Type} n (a : H 1 W) (x : H n W)
    → T (suc n) (raise n a x) ≡ subst (λ j → H j (RP × W)) (total-suc-degree n)
      (raise₂ (n +' n) (T 1 a) (T n x))
  T-raise zero = T-Cartan 1 zero
  T-raise (suc n) = T-Cartan 1 (suc n)

  -- The only low-degree input used in the Cartan step.
  T-one : ∀ {W : Type} (a : H 1 W) →
    T 1 a ≡ plus 2 (cupH 1 1 uH (pullH 1 snd a)) (cupH 1 1 (pullH 1 snd a) (pullH 1 snd a))
  T-one {W} a = detect-three (T 1 a) (polynomial 2 row)
    (vanish 1 0 (2 , refl) (0 , refl) a ∙ sym (read 2 row 0 (2 , refl)))
    (coefficient-bound 2 1 (1 , refl) (SqIneq 1 0 (1 , refl)) (T 1 a)
      ∙ T-coefficient 1 0 (1 , refl) a ∙ SqH-zero-deg1 a ∙ sym (read 2 row 1 (1 , refl)))
    (coefficient-bound 2 2 ≤-refl (SqIneq 1 1 ≤-refl) (T 1 a)
      ∙ T-coefficient 1 1 ≤-refl a ∙ SqH-top 1 a ∙ sym (read 2 row 2 ≤-refl))
    ∙ cong₂ (plus 2)
      (cong (raise 1 uH) (cong (λ y → plus 1 y (pullH 1 snd a)) (raise-zero 0 uH)
        ∙ E.lUnitₕ 1 (pullH 1 snd a)))
      (pull-cup 1 1 snd a a)
    where
    open Native W
    row : Array
    row 1 = a
    row 2 = cupH 1 1 a a
    row n = zeroH n

module Iterated (X : Type) (D : ℕ) where
  open Tests X D
  open Test
  W = RP × X
  Z = RP × W
  u v : H 1 Z
  u = uH
  v = pullH 1 snd uH

  module Apply (A : Test Z)
    (up : ∀ n i x → run A (suc n) i (raise n u x) ≡ run A n (U i) x)
    (vp : ∀ n i x → run A (suc n) i (raise n v x) ≡ run A n (V i) x) where

    opaque
      -- Substitution u + v = 1 removes the extra factor in T(v) = uv + v².
      quadratic : ∀ n i x → run A (suc (suc n)) i (raise₂ n (T 1 uH) x) ≡ run A n (V i) x
      quadratic n i x = cong (run A _ i)
        (cong (λ t → raise₂ n t x) (T-one uH)
          ∙ raise₂-add-left n (cupH 1 1 u v) (cupH 1 1 v v) x
          ∙ cong₂ (plus _) (raise-assoc n u v x) (raise-assoc n v v x))
        ∙ linear A _ i _ _
        ∙ cong₂ (plus D)
            (up (suc n) i _ ∙ vp n (U i) x)
            (vp (suc n) i _ ∙ vp n (V i) x ∙ pascal A n (V i) x)
        ∙ E.commₕ D _ _ ∙ sym (E.assocₕ D a b b) ∙ cong (plus D a) (doubleH D b) ∙ E.rUnitₕ D a
        where
        a b : H D X
        a = run A n (V i) x
        b = run A n (U (V i)) x

      cartan : ∀ n i x → run A (suc n +' suc n) i (T (suc n) (raise n uH x))
        ≡ run A (n +' n) (V i) (T n x)
      cartan n i x = cong (run A _ i) (T-raise n uH x)
        ∙ sym (λ j → run A (total-suc-degree n j) i
            (subst-filler (λ t → H t Z) (total-suc-degree n) (raise₂ (n +' n) (T 1 uH) (T n x)) j))
        ∙ quadratic (n +' n) i (T n x)

    drop : Z → W
    drop (u , v , x) = u , x

    first : ∀ d n → ℕ → H n W → H D X
    first d n p a = run A (n +' n) (d , p + d) (T n a)
    second : ∀ d p n → ℕ → H n W → H D X
    second d p n q a = run A n (q + d , p + d) (pullH n drop a)

    module First (m d : ℕ) = Total.Integrate X m D (first d)
      (λ n p a b → cong (run A _ (d , p + d)) (Total.T-add W n a b) ∙ linear A _ _ _ _)
      (λ n p → cartan n (d , p + d))
    module Second (m d p : ℕ) = Total.Integrate X m D (second d p)
      (λ n q a b → cong (run A _ (q + d , p + d)) (pull-add n drop a b) ∙ linear A _ _ _ _)
      (λ n q a → cong (run A _ (q + d , p + d)) (pull-raise n drop uH a) ∙ up n _ _)
