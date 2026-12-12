{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-suc)
open import Cubical.Data.Nat.Order
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetQuotients as Q
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; hLevelEM)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import LW.CohBase using (H; pullH)
open import Sphere.WhiteheadSquareStability using (suspensionEquiv; suspensionEquiv-formula)
open import Hopf.StableRecognitionStep using (module Comparison; module Stable)
open import Hopf.StableRecognition using (ι)
import Hopf.RawCompatibility as RC

-- Homotopies need one less level of connectivity than maps. Passing to
-- cohomology therefore retains injectivity at the endpoint of the range.
opaque
  cohom-injective : ∀ {X Y : Type} (n : ℕ) (f : X → Y)
    → isConnectedFun (suc n) f
    → (a b : H n Y) → pullH n f a ≡ pullH n f b → a ≡ b
  cohom-injective {X} {Y} n f conn =
    ST.elim2 (λ a b → isProp→isSet (isPropΠ (λ _ → ST.squash₂ a b)))
      λ a b p → PT.rec (ST.squash₂ _ _) (descend a b)
        (Iso.fun (ST.PathIdTrunc₀Iso {A = X → EM ℤ/2 n}
          {a = λ x → a (f x)} {b = λ x → b (f x)}) p)
    where
    descend : (a b : Y → EM ℤ/2 n)
      → Path (X → EM ℤ/2 n) (λ x → a (f x)) (λ x → b (f x))
      → ST.∣ a ∣₂ ≡ ST.∣ b ∣₂
    descend a b p = cong ST.∣_∣₂ (funExt
      (Iso.inv (elim.isIsoPrecompose f (suc n)
        (λ y → (a y ≡ b y) , isOfHLevelPath' (suc n) (hLevelEM ℤ/2 n) (a y) (b y))
        conn) (funExt⁻ p)))

  cancel-injective : ∀ {ℓ ℓ' ℓ''} {A : Type ℓ} {B : Type ℓ'} {C : Type ℓ''}
    (f : B → C) (g : A → B)
    → (∀ x y → f x ≡ f y → x ≡ y)
    → isEquiv (λ a → f (g a)) → isEquiv g
  cancel-injective {A = A} {C = C} f g inj composite = isoToIsEquiv
    (iso g (λ b → invEq e (f b))
      (λ b → inj _ b (secEq e (f b))) (retEq e))
    where
    e : A ≃ C
    e = (λ a → f (g a)) , composite

module Endpoint (m : ℕ) where
  open Comparison m

  opaque
    reflect-injective : ∀ r → r ≤ m
      → (a b : H (suc (m + r)) (EM ℤ/2 (suc m)))
      → pullH (suc (m + r)) cmp a ≡ pullH (suc (m + r)) cmp b → a ≡ b
    reflect-injective r range = cohom-injective (suc (m + r)) cmp
      (isConnectedFun≤ (suc (suc (m + r))) bound cmp le connected)
      where
      le : suc (suc (m + r)) ≤ bound
      le = subst (suc (suc (m + r)) ≤_) (sym (cong suc (+-suc m m)))
        (suc-≤-suc (suc-≤-suc (≤-+ˡ {k = m} range)))

module Boundary (adem : RC.GeometricAdem) where
  open Stable adem using (ρ)

  -- A calculation on the diagonal H^(2m)(K(m)) suffices for the
  -- first stable input. No surjectivity of the Ganea pullback is assumed.
  step : ∀ n r → r ≤ suc n
    → isEquiv (ρ (suc n) r) → isEquiv (ρ (suc (suc n)) r)
  step n r range prev = cancel-injective (pullH _ cmp) (ρ (suc m) r)
    (Endpoint.reflect-injective m r range)
    (subst isEquiv (sym (funExt triangle))
      (compEquiv (ρ m r , prev) (fst (suspensionEquiv (n + r) (EM∙ ℤ/2 m))) .snd))
    where
    m = suc n
    open Comparison m
    triangle : ∀ a → pullH (suc (m + r)) cmp (ρ (suc m) r a) ≡
      suspensionEquiv (n + r) (EM∙ ℤ/2 m) .fst .fst (ρ m r a)
    triangle = Q.elimProp (λ _ → ST.squash₂ _ _) λ w → commute w
      ∙ sym (suspensionEquiv-formula (n + r) (EM∙ ℤ/2 m) (RC.eval m w (ι m)))
