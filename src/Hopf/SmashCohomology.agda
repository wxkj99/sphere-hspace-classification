{-# OPTIONS --safe #-}
module Hopf.SmashCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.Pushout.Base using (inl; inr)
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; ⋀→Homogeneous≡)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import LW.CohBase using (H; pullH)

-- Restriction to the product detects a class on a smash product. The
-- representative homotopy is chosen only under propositional truncation.
opaque
  restriction-injective : (A B : Pointed₀) (n : ℕ) (x y : H n (A ⋀ B))
    → pullH n inr x ≡ pullH n inr y → x ≡ y
  restriction-injective A B n = ST.elim2
    (λ x y → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) on-representatives
    where
    on-representatives : (f g : A ⋀ B → EM ℤ/2 n)
      → Path (H n (typ A × typ B))
        ST.∣ (λ xy → f (inr xy)) ∣₂ ST.∣ (λ xy → g (inr xy)) ∣₂
      → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
    on-representatives f g same = PT.rec (ST.squash₂ _ _)
      (λ p → cong ST.∣_∣₂ (⋀→Homogeneous≡
        (λ y → sym (isHomogeneousEM n (f (inl tt))) ∙ isHomogeneousEM n y)
        (λ x y → funExt⁻ p (x , y)))) (Iso.fun ST.PathIdTrunc₀Iso same)
