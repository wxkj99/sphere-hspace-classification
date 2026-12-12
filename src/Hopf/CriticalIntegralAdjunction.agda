{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralAdjunction where

open import Cubical.Foundations.Prelude hiding (lower; lift)
open import Cubical.Foundations.Pointed using (Pointed₀; typ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Data.Unit using (Unit; tt)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω)
open import Hopf.LoopingAction using (τ)
open import Hopf.CriticalEvaluationSuspension using (adj; adj-evaluation; up)
import Hopf.CriticalEvaluationCore as S

pull-comp : ∀ {X Y Z : Type} n (f : X → Y) (g : Y → Z) (a : S.H n Z)
  → S.pull n f (S.pull n g a) ≡ S.pull n (λ x → g (f x)) a
pull-comp n f g = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

pull-id : ∀ {X : Type} n (a : S.H n X) → S.pull n (λ x → x) a ≡ a
pull-id n = ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)

-- A finite list of actual loop maps, together with the map obtained by
-- adjoining their loop coordinates one at a time.
module Along (X : ℕ → Pointed₀) where
  Chain : ℕ → Type
  Chain zero = Unit
  Chain (suc n) = Chain n × (typ (X n) → typ (Ω (X (suc n))))

  lower : ∀ n d → Chain n → S.H (n + d) (typ (X n)) → S.H d (typ (X 0))
  lower zero d es a = a
  lower (suc n) d (es , e) a = lower n d es
    (S.pull (n + d) e (τ (X (suc n)) (n + d) a))

  lift : ∀ n → Chain n → (S.P → typ (X 0)) → S.SuspP n → typ (X n)
  lift zero es f = f
  lift (suc n) (es , e) f = adj (X (suc n)) (λ x → e (lift n es f x))

  module Inputs (d : ℕ) (u : ∀ n → S.H (n + d) (typ (X n))) where
    Covers : ∀ n → Chain n → Type
    Covers zero es = Unit
    Covers (suc n) (es , e) = Covers n es ×
      (S.pull (n + d) e (τ (X (suc n)) (n + d) (u (suc n))) ≡ u n)

    opaque
      lower-values : ∀ n es → Covers n es → lower n d es (u n) ≡ u 0
      lower-values zero es p = refl
      lower-values (suc n) (es , e) (old , step) =
        cong (lower n d es) step ∙ lower-values n es old

  opaque
    evaluation : ∀ n d es f (a : S.H (n + d) (typ (X n)))
      → S.pull (n + d) (lift n es f) a ≡ S.σ n d (S.pull d f (lower n d es a))
    evaluation zero d es f a = refl
    evaluation (suc n) d (es , e) f a =
      adj-evaluation (X (suc n)) (λ x → e (lift n es f x)) (n + d) a
        ∙ cong (up (n + d))
          (sym (pull-comp (n + d) (lift n es f) e (τ (X (suc n)) (n + d) a))
            ∙ evaluation n d es f (S.pull (n + d) e (τ (X (suc n)) (n + d) a)))
