{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.Projective.Comparison where

open import Hopf.Projective.Base hiding (_⊕_)
import Cubical.Data.Sum as Sum
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (+ₖ≡id-ℤ/2)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as E
open import Connectivity using (pointed-level)
open import Hopf.Deloop.Base using (Map)
open import Hopf.PrimaryFiber using (F; f₀; restrict; axis)
open import Hopf.Lifting using (fiber-elim)
open import Hopf.Projective.Meridian using (invariant; rel)
open import Hopf.Projective.Powers using (x; cases)
open import Hopf.Projective.LoopProduct using (pairing)
open import Hopf.Projective.Tensor public using (X; module Test)
open import Hopf.Projective.Construction public using (Y)
open import Hopf.Projective.Construction renaming (module At to Lifted)
import Hopf.Projective.Action as Action
import Hopf.Projective.Gap as Gap

private
  zero-pair : ∀ h b → pairing h (O h) b ≡ O (suc (h + h))
  zero-pair zero b = Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} 0 1 b
  zero-pair (suc h) b = Cup.0ₖ-⌣ₖ {G'' = ℤ/2Ring} (suc h) (suc (suc h)) b

  classify : ∀ n → 0 < n → (a : H (suc n) Y) → (a ≡ zeroH (suc n)) ⊎ (a ≡ σ n (x n))
  classify n pos a = let e = σ n {Z = RP} , σ-equiv n pos (O 1) in
    Sum.rec (λ p → inl (sym (secEq e a) ∙ cong (σ n) p ∙ σ-zero n pos (O 1)))
            (λ p → inr (sym (secEq e a) ∙ cong (σ n) p)) (cases n (invEq e a))

module At (k : ℕ) where
  open Lifted k public using (Witness; exists; g; j; h; d; m)
  open Lifted k using (correction; coeff; coeff-shift; t; coprod)
  open Test k public using (project; D)
  open Action.At j m using (act; act-zero)
  module U = Gap.Test j coeff (Test.coefficient k) coeff-shift
  N = m + h

  applied : ∀ e → H (m + e) (F j m) → H (m + e) X
  applied e η = apply m (m + e) D (pull (m + e)
    (axis j m) (restrict j m (m + e) η))

  module _ (w : Witness) where
    opaque
      off : ∀ e → 0 < e → e < d → ¬ (e ≡ h) → (η : H (m + e) (F j m))
        → pull (m + e) (g w) η ≡ zeroH (m + e)
      off e p b ne η = Sum.rec (λ q → q)
        (λ q → Empty.rec (U.off e p b ne (invariant n pos U.τ (g w) fixed (x n) η at-origin q)))
        (classify n pos (pull (suc n) (g w) η))
        where
        n : ℕ
        n = d + e
        pos : 0 < n
        pos = ≤-trans (pow2-positive (suc j)) ≤SumLeft
        at-origin : pull n U.z (x n) ≡ zeroH n
        at-origin = subst (λ i → pull i U.z (x i) ≡ zeroH i) (+-assoc h h e) (U.high (h + e))
        fixed : ∀ u → g w (rel U.τ u) ≡ g w (snd u)
        fixed ((q , a) , y) = sym (coprod w q y)
          ∙ cong (λ z → act z (g w y)) (cong (λ z → pairing h z (t (ev (at y)))) a ∙ zero-pair h (t (ev (at y))))
          ∙ act-zero _

      -- After subtracting the axis value, the target is sufficiently truncated for fiber-elim.
      lost : (η : H N (F j m)) → pull N (g w) η ≡ zeroH N → applied h η ≡ zeroH N
      lost = ST.elim (λ _ → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) λ f q →
        PT.rec2 (ST.squash₂ _ _) (λ r p → cong ST.∣_∣₂ (funExt λ (a , y) →
          sym (E.rUnitₖ {G = ℤ/2} N _) ∙ cong (f (act (correction a y) (f₀ j m)) ⊕_) (sym p)
          ∙ cong (λ u → fst u (correction a y))
            (fiber-elim j m (suc h) (suc-≤-suc ≤SumLeft) level (V f) (g w y))
          ∙ cong₂ _⊕_ (cong f (coprod w a y) ∙ funExt⁻ r (shift a y)) (funExt⁻ r y)
          ∙ E.rUnitₖ {G = ℤ/2} N _)) (Iso.fun ST.PathIdTrunc₀Iso q) (path N zero-<suc (f (f₀ j m)))
        where
        _⊕_ : K N → K N → K N
        _⊕_ = E._+ₖ_ {G = ℤ/2} {n = N}
        V : (F j m → K N) → F j m → Map m N
        V f y .fst z = f (act z y) ⊕ f y
        V f y .snd = cong (λ u → f u ⊕ f y) (act-zero y) ∙ +ₖ≡id-ℤ/2 N (f y)
        level : isOfHLevel (2 + h) (Map m N)
        level = pointed-level m (suc h) (isConnectedEM m)
          (subst (λ r → isOfHLevel r (K N)) (cong suc (sym (+-suc m h))) (hLevelEM ℤ/2 N))

      critical : (η : H N (F j m)) → ¬ (applied h η ≡ zeroH N)
        → pull N (g w) η ≡ σ (d + h) (x (d + h))
      critical η detected = Sum.rec (λ p → Empty.rec (detected (lost η p))) (λ p → p)
        (classify (d + h) (≤-trans (pow2-positive j) ≤SumRight) (pull N (g w) η))
