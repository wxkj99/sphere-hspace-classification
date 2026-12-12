{-# OPTIONS --cubical --safe #-}
{-
  Instantiation of the uniform Cayley–Dickson construction at
  B = K(ℤ,2) = coHomK 2, conj = -ₖ.
-}
module Quaternion.Instance where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Path
open import Cubical.Data.Nat
open import Cubical.Data.Bool
open import Cubical.HITs.S1 hiding (encode ; decode)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.Truncation as T
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties

open import Quaternion.Uniform

K2 : Type
K2 = coHomK 2

conjK : K2 → K2
conjK = -ₖ_ {n = 2}

σK : (g : K2) → g ≡ conjK (conjK g)
σK g = sym (-ₖ^2 g)

-- loops at the base point, parametrised by S¹
σ₀ : S¹ → Path K2 (0ₖ 2) (0ₖ 2)
σ₀ a = cong ∣_∣ₕ (merid a ∙ sym (merid base))

σ₀-is-Kn→ΩKn+1 : (a : S¹) → Kn→ΩKn+1 1 ∣ a ∣ₕ ≡ σ₀ a
σ₀-is-Kn→ΩKn+1 a = refl

-- conj acts by −1 on loops (uniformly in a, no induction on a needed)
cong-conj-σ₀ : (a : S¹) → cong conjK (σ₀ a) ≡ sym (σ₀ a)
cong-conj-σ₀ a =
     cong-∙ (λ x → conjK ∣ x ∣ₕ) (merid a) (sym (merid base))
  ∙∙ cong (cong ∣_∣ₕ (merid base ∙ sym (merid a)) ∙_)
          (cong sym (cong (cong ∣_∣ₕ) (rCancel (merid base))))
  ∙∙ sym (rUnit _)
   ∙ cong (cong ∣_∣ₕ) (sym (symDistr (merid a) (sym (merid base))))

------------------------------------------------------------------------
-- hc : σ ∙ conj p' ∙ p' ≡ refl, uniformly in g

private
  hc₁ : (x : coHomK 1)
      → refl ∙ cong conjK (Kn→ΩKn+1 1 x) ∙ Kn→ΩKn+1 1 x ≡ refl
  hc₁ = T.elim (λ _ → isOfHLevelSuc 2 (isOfHLevelTrunc 4 _ _ _ _))
    λ a → cong (λ z → refl ∙ z ∙ σ₀ a) (cong-conj-σ₀ a)
        ∙ sym (lUnit _) ∙ lCancel (σ₀ a)

  hc₀ : (p' : Path K2 (0ₖ 2) (0ₖ 2)) → σK (0ₖ 2) ∙ cong conjK p' ∙ p' ≡ refl
  hc₀ p' = subst (λ ω → refl ∙ cong conjK ω ∙ ω ≡ refl)
                 (Iso.sec (Iso-Kn-ΩKn+1 1) p')
                 (hc₁ (ΩKn+1→Kn 1 p'))

hcK : (g : K2) (p' : conjK g ≡ g) → σK g ∙ cong conjK p' ∙ p' ≡ refl
hcK = T.elim (λ _ → isOfHLevelΠ 4 λ _ → isOfHLevelPath 4 (isOfHLevelPath 4 (isOfHLevelTrunc 4) _ _) _ _)
             (sphereElim 1 (λ _ → isOfHLevelΠ 2 λ _ → isOfHLevelTrunc 4 _ _ _ _) hc₀)

------------------------------------------------------------------------
-- uniform parametrisation of loops by Susp Bool

private
  untr : coHomK 1 → S¹
  untr = T.rec isGroupoidS¹ (λ x → x)

  untr-sec : (y : coHomK 1) → ∣ untr y ∣ₕ ≡ y
  untr-sec = T.elim (λ _ → isOfHLevelPath 3 (isOfHLevelTrunc 3) _ _) (λ a → refl)

  e₀ : Susp Bool → Path K2 (0ₖ 2) (0ₖ 2)
  e₀ y = σ₀ (SuspBool→S¹ y)

  e₀⁻ : Path K2 (0ₖ 2) (0ₖ 2) → Susp Bool
  e₀⁻ ω = S¹→SuspBool (untr (ΩKn+1→Kn 1 ω))

  e₀-sec : (ω : Path K2 (0ₖ 2) (0ₖ 2)) → e₀ (e₀⁻ ω) ≡ ω
  e₀-sec ω = cong σ₀ (S¹→SuspBool→S¹ _)
           ∙ cong (Kn→ΩKn+1 1) (untr-sec (ΩKn+1→Kn 1 ω))
           ∙ Iso.sec (Iso-Kn-ΩKn+1 1) ω

  σ₀-base : σ₀ base ≡ refl
  σ₀-base = cong (cong ∣_∣ₕ) (rCancel (merid base))

  dc-refl : ∀ {ℓ} {A : Type ℓ} {x y : A} (r : x ≡ y) → sym r ∙∙ refl ∙∙ r ≡ refl
  dc-refl = J (λ _ r → sym r ∙∙ refl ∙∙ r ≡ refl)
              (sym (doubleCompPath-filler refl refl refl))

-- opaque: conversion never unfolds eK (only compares its arguments)
opaque
  eK : (g : K2) → Susp Bool → g ≡ g
  eK g y = fst (baseChange 1 g) (e₀ y)

eK⁻ : (g : K2) → g ≡ g → Susp Bool
eK⁻ g ω = e₀⁻ (invEq (baseChange 1 g) ω)

opaque
  unfolding eK

  eK-sec : (g : K2) (ω : g ≡ g) → eK g (eK⁻ g ω) ≡ ω
  eK-sec g ω = cong (fst (baseChange 1 g)) (e₀-sec _) ∙ secEq (baseChange 1 g) ω

  eKN : (g : K2) → eK g north ≡ refl
  eKN g = cong (fst (baseChange 1 g)) σ₀-base ∙ dc-refl (rUnitₖ 2 g)

  eKS : (g : K2) → eK g south ≡ refl
  eKS g = cong (fst (baseChange 1 g)) σ₀-base ∙ dc-refl (rUnitₖ 2 g)

  eK-def : (g : K2) (y : Susp Bool) → eK g y ≡ fst (baseChange 1 g) (e₀ y)
  eK-def g y = refl

------------------------------------------------------------------------
-- the instance

open CD K2 conjK σK eK eK⁻ eK-sec eKN eKS hcK public

-- the 3-sphere and its multiplication, as the fibre over the base point
S³' : Type
S³' = Q (0ₖ 2) (0ₖ 2)

_⋆_ : S³' → S³' → S³'
_⋆_ = µ
