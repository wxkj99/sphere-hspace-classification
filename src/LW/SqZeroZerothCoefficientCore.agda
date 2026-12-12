{-# OPTIONS --safe --cubical --lossy-unification #-}
module LW.SqZeroZerothCoefficientCore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Sum using (_⊎_ ; inl ; inr)
open import Cubical.Data.Empty as Empty using (⊥ ; isProp⊥)
open import Cubical.Algebra.Ring using (RingStr)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.HITs.EilenbergMacLane1 using (emloop)
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Connected using (isConnectedPath)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isConnectedEM)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
  using (⌣ₖ-0ₖ ; ⌣ₖ-1ₖ)
open import Cubical.Cohomology.EilenbergMacLane.Groups.RPinf
  using (RP→EM-ℤ/2-CharacIso)
open import LW.Steenrod.Base using (Sq ; SqTot ; SqIneq)
open import LW.Steenrod.SumTemp2 using (projˣ ; ⌣ₖ₂)
open import LW.CohBase
open PlusBis

private
  variable ℓ : Level
  E₀ = EM ℤ/2 0
  E₁ = EM ℤ/2 1
  E₂ = EM ℤ/2 2

  cup₁₀ : E₁ → E₀ → E₁
  cup₁₀ = ⌣ₖ₂ {n = 1} {m = 0}
  cup₁₁ : E₁ → E₁ → E₂
  cup₁₁ = ⌣ₖ₂ {n = 1} {m = 1}
  add₁ : E₁ → E₁ → E₁
  add₁ = _+ₖ_ {G = ℤ/2} {n = 1}
  add₂ : E₂ → E₂ → E₂
  add₂ = _+ₖ_ {G = ℤ/2} {n = 2}

opaque
  degree-subst-id : (n : ℕ) (p : n ≡ n) (x : EM ℤ/2 n)
    → subst (EM ℤ/2) p x ≡ x
  degree-subst-id n p x =
    (λ i → subst (EM ℤ/2) (isSetℕ n n p refl i) x) ∙ transportRefl x

  charac₁-inv : (a : E₀) (b u : E₁)
    → Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , b) u ≡ add₁ (cup₁₀ u a) b
  charac₁-inv a b u = cong (λ z → add₁ z b) (transportRefl (cup₁₀ u a))

  charac₂-inv : (a : E₀) (b : E₁) (c : E₂) (u : E₁)
    → Iso.inv (RP→EM-ℤ/2-CharacIso 2) ((a , b) , c) u
      ≡ add₂ (cup₁₁ u (add₁ (cup₁₀ u a) b)) c
  charac₂-inv a b c u = cong (λ z → add₂ z c)
    (transportRefl (cup₁₁ u (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , b) u))
     ∙ cong (cup₁₁ u) (charac₁-inv a b u))

  EM₁-mere-path : (b : E₁) → PT.∥ b ≡ 0ₖ {G = ℤ/2} 1 ∥₁
  EM₁-mere-path = EM→Prop ℤ/2 0 (λ _ → PT.squash₁) PT.∣ refl ∣₁

  charac₁-zero : Iso.inv (RP→EM-ℤ/2-CharacIso 1) (0ₖ {G = ℤ/2} 0 , 0ₖ {G = ℤ/2} 1) ≡ (λ _ → 0ₖ {G = ℤ/2} 1)
  charac₁-zero = funExt λ u → charac₁-inv (0ₖ {G = ℤ/2} 0) (0ₖ {G = ℤ/2} 1) u
    ∙ cong (λ z → add₁ z (0ₖ {G = ℤ/2} 1)) (⌣ₖ-0ₖ {G'' = ℤ/2Ring} 1 0 u)
    ∙ rUnitₖ {G = ℤ/2} 1 (0ₖ {G = ℤ/2} 1)

  charac₁-one : Iso.inv (RP→EM-ℤ/2-CharacIso 1)
    (RingStr.1r (snd ℤ/2Ring) , 0ₖ {G = ℤ/2} 1) ≡ idfun E₁
  charac₁-one = funExt λ u → charac₁-inv (RingStr.1r (snd ℤ/2Ring)) (0ₖ {G = ℤ/2} 1) u
    ∙ cong (λ z → add₁ z (0ₖ {G = ℤ/2} 1))
        (⌣ₖ-1ₖ {G'' = ℤ/2Ring} 1 u ∙ degree-subst-id 1 (+'-comm 0 1) u)
    ∙ rUnitₖ {G = ℤ/2} 1 u

  either-prefix : ∀ {ℓ} {X : Type ℓ} (u v x y : X)
    → x ≡ y → (y ≡ u) ⊎ (y ≡ v) → (x ≡ u) ⊎ (x ≡ v)
  either-prefix u v x y p (inl q) = inl (p ∙ q)
  either-prefix u v x y p (inr q) = inr (p ∙ q)

  mere-either-prefix : ∀ {ℓ} {X : Type ℓ} (u v x y : X)
    → x ≡ y → PT.∥ (y ≡ u) ⊎ (y ≡ v) ∥₁ → PT.∥ (x ≡ u) ⊎ (x ≡ v) ∥₁
  mere-either-prefix u v x y p = PT.map (either-prefix u v x y p)

  coefficient-choices : (a : E₀) →
    (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , 0ₖ {G = ℤ/2} 1) ≡ idfun E₁)
    ⊎ (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , 0ₖ {G = ℤ/2} 1) ≡ (λ _ → 0ₖ {G = ℤ/2} 1))
  coefficient-choices = ℤ/2-elim (inr charac₁-zero) (inl charac₁-one)

  coefficient-dichotomy : (a : E₀) (b : E₁) → PT.∥
    (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , b) ≡ idfun E₁)
    ⊎ (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , b) ≡ (λ _ → 0ₖ {G = ℤ/2} 1)) ∥₁
  coefficient-dichotomy a b = PT.rec PT.squash₁
    (λ p → mere-either-prefix (idfun E₁) (λ _ → 0ₖ {G = ℤ/2} 1)
      (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , b))
      (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , 0ₖ {G = ℤ/2} 1))
      (cong (λ z → Iso.inv (RP→EM-ℤ/2-CharacIso 1) (a , z)) p)
      PT.∣ coefficient-choices a ∣₁)
    (EM₁-mere-path b)

  EM₁-map-dichotomy : (f : E₁ → E₁)
    → PT.∥ (f ≡ idfun E₁) ⊎ (f ≡ (λ _ → 0ₖ {G = ℤ/2} 1)) ∥₁
  EM₁-map-dichotomy f = mere-either-prefix (idfun E₁) (λ _ → 0ₖ {G = ℤ/2} 1) f
    (Iso.inv (RP→EM-ℤ/2-CharacIso 1) (Iso.fun (RP→EM-ℤ/2-CharacIso 1) f))
    (sym (Iso.ret (RP→EM-ℤ/2-CharacIso 1) f))
    (coefficient-dichotomy (fst (Iso.fun (RP→EM-ℤ/2-CharacIso 1) f))
      (snd (Iso.fun (RP→EM-ℤ/2-CharacIso 1) f)))

  middle-projection : (p : 1 ≤ 2) (v : (EM ℤ/2) ˣ 2)
    → projˣ (EM ℤ/2) 2 1 p v ≡ snd (fst v)
  middle-projection p v =
    cong (λ q → projˣ (EM ℤ/2) 2 1 q v) (isProp≤ p (1 , refl))
    ∙ transportRefl (snd (fst v))

  EM₁→set-constant : ∀ {ℓ} {Y : Type ℓ} → isSet Y → (f : E₁ → Y)
    → (y : E₁) → f y ≡ f (0ₖ {G = ℤ/2} 1)
  EM₁→set-constant h f = EM→Prop ℤ/2 0 (λ y → h (f y) (f (0ₖ {G = ℤ/2} 1))) refl

  EM₂-loop-mere-null : (b : E₂) (p : b ≡ b) → PT.∥ p ≡ refl ∥₁
  EM₂-loop-mere-null b p = TR.rec PT.squash₁ PT.∣_∣₁
    (fst (isConnectedPath 1 (isConnectedPath 2 (isConnectedEM {G' = ℤ/2} 2) b b) p refl))
