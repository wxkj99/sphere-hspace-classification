{-# OPTIONS --safe #-}
module Hopf.SmashTwoBaseCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (isHomogeneous)
open import Cubical.Foundations.HLevels using (isPropΠ)
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Foundations.GroupoidLaws using (assoc; symDistr)
open import Cubical.Foundations.Path using (PathP≡compPath; compPathl-cancel; compPathr-cancel)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.HITs.SmashProduct.Base
  using (Smash; basel; baser; proj; gluel; gluer; ⋀→Smash; Smash→⋀; ⋀→Homogeneous≡)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import LW.CohBase using (H; pullH)

private
  -- The second collapsed axis changes its endpoint from basel to baser.
  -- This ordinary path cancellation supplies exactly the required square.
  cancel-leg : ∀ {ℓ} {X : Type ℓ} {u v w z : X}
    (l : u ≡ v) (q : u ≡ w) (r : z ≡ w)
    → sym (sym l ∙∙ q ∙∙ sym r) ∙ (sym l ∙ q) ≡ r
  cancel-leg l q r = cong (_∙ (sym l ∙ q))
    (cong sym (doubleCompPath≡compPath (sym l) q (sym r))
      ∙ symDistr (sym l) (q ∙ sym r)
      ∙ cong (_∙ l) (symDistr q (sym r)))
    ∙ sym (assoc (r ∙ sym q) l (sym l ∙ q))
    ∙ cong ((r ∙ sym q) ∙_) (compPathl-cancel l q)
    ∙ compPathr-cancel q r

bridge-section : (A B : Pointed₀) (x : Smash A B)
  → ⋀→Smash (Smash→⋀ x) ≡ x
bridge-section A B basel = refl
bridge-section A B baser = sym (gluel (pt A)) ∙ gluer (pt B)
bridge-section A B (proj x y) = refl
bridge-section A B (gluel x i) = refl
bridge-section A B (gluer y i) j = square j i
  where
  l = gluel {A = A} {B = B} (pt A)
  q = gluer {A = A} {B = B} (pt B)
  r = gluer {A = A} {B = B} y
  square : PathP (λ j → proj (pt A) y ≡ (sym l ∙ q) j)
    (sym (sym l ∙∙ q ∙∙ sym r)) r
  square = transport (sym (PathP≡compPath (sym (sym l ∙∙ q ∙∙ sym r)) (sym l ∙ q) r))
    (cancel-leg l q r)

-- The bridge preserves proj literally. The section therefore transfers
-- the existing homogeneous uniqueness theorem without changing the cup
-- cocycle or either of its two collapsed-axis paths.
homogeneous-ext : (A B : Pointed₀) {D : Type}
  (f g : Smash A B → D) → isHomogeneous (D , f basel)
  → ((x : typ A) (y : typ B) → f (proj x y) ≡ g (proj x y)) → f ≡ g
homogeneous-ext A B f g hom agree = funExt λ x →
  sym (cong f (bridge-section A B x))
    ∙ funExt⁻ (⋀→Homogeneous≡
        {f = λ z → f (⋀→Smash z)} {g = λ z → g (⋀→Smash z)} hom agree) (Smash→⋀ x)
    ∙ cong g (bridge-section A B x)

quotient : (A B : Pointed₀) → typ A × typ B → Smash A B
quotient A B (x , y) = proj x y

opaque
  restriction-injective : (A B : Pointed₀) (n : ℕ) (x y : H n (Smash A B))
    → pullH n (quotient A B) x ≡ pullH n (quotient A B) y → x ≡ y
  restriction-injective A B n = ST.elim2
    (λ x y → isProp→isSet (isPropΠ λ _ → ST.squash₂ _ _)) on-representatives
    where
    on-representatives : (f g : Smash A B → EM ℤ/2 n)
      → Path (H n (typ A × typ B))
        ST.∣ (λ xy → f (proj (xy .fst) (xy .snd))) ∣₂
        ST.∣ (λ xy → g (proj (xy .fst) (xy .snd))) ∣₂
      → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
    on-representatives f g same = PT.rec (ST.squash₂ _ _)
      (λ p → cong ST.∣_∣₂ (homogeneous-ext A B f g
        (λ y → sym (isHomogeneousEM n (f basel)) ∙ isHomogeneousEM n y)
        (λ x y → funExt⁻ p (x , y)))) (Iso.fun ST.PathIdTrunc₀Iso same)
