{-# OPTIONS --safe --lossy-unification #-}
module Hopf.Adem.Cartan where

open import Topology
open import LW.CohBase using (H; pullH; T; cupH)
open import LW.StableAlgebra
open import LW.Division using (RP) renaming (u to uH)
open import LW.Coefficients using (SqH-zero-deg1; line-as)
open import LW.Stability using (total-suc-degree; T-raise)
open import Hopf.Adem.Expansion using (module Total)
open import Hopf.Adem.Extension

opaque
  natural : ∀ {W Z : Type} n (f : Z → W) (a : H n W)
    → T n (pullH n f a) ≡ pullH (n +' n) (λ z → fst z , f (snd z)) (T n a)
  natural n f = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

  T-one : ∀ {W : Type} (a : H 1 W) →
    T 1 a ≡ plus 2 (cupH 1 1 uH (pullH 1 snd a)) (cupH 1 1 (pullH 1 snd a) (pullH 1 snd a))
  T-one a = line-as a a (cupH 1 1 a a) (SqH-zero-deg1 a) refl
    ∙ cong (plus 2 (raise 1 uH (pullH 1 snd a))) (pull-cup 1 1 snd a a)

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
            (vp (suc n) i _ ∙ vp n (V i) x)
        ∙ balance A n (V i) x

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
