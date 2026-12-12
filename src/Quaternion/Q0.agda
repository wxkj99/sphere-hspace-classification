{-# OPTIONS --cubical --safe --guardedness #-}
{-# OPTIONS --cubical --safe #-}
-- basic facts about the 3-sphere S³' = Q 0 0 with its multiplication _⋆_
module Quaternion.Q0 where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.HITs.S1
open import Cubical.HITs.S2
open import Cubical.HITs.S3
open import Cubical.HITs.Susp
open import Cubical.HITs.Join
open import Cubical.HITs.Truncation as T
open import Cubical.Homotopy.Connected
open import Cubical.ZCohomology.Base
open import Cubical.ZCohomology.GroupStructure
open import Cubical.ZCohomology.Properties

open import Quaternion.Instance
open import Quaternion.Sphere

-- (c) suspension presentation
ΦIso : Iso (Susp S²) S³'
ΦIso = compIso (invIso S³IsoSuspS²)
               (invIso (compIso (joinIso ΩK2IsoS¹ ΩK2IsoS¹) joinS¹S¹IsoS³))

Φ : Susp S² ≃ S³'
Φ = isoToEquiv ΦIso

ΦN : fst Φ north ≡ one
ΦN = cong inl (Kn→ΩKn+10ₖ 1)

ΦS : fst Φ south ≡ one
ΦS = cong inl (Kn→ΩKn+10ₖ 1)

-- (a) connectivity
isConnectedS³' : isConnected 2 S³'
isConnectedS³' =
  isConnectedRetractFromIso 2 (invIso ΦIso)
    (isConnectedSusp 1 (∣ base ∣ₕ , λ y → isOfHLevelTrunc 1 _ _))

-- elimination into propositions over S³'
propElimS³' : ∀ {ℓ} (P : S³' → Type ℓ) → ((x : S³') → isProp (P x))
            → P one → (x : S³') → P x
propElimS³' P pP p₀ x =
  T.rec (pP x) (λ q → subst P q p₀) (fst (isConnectedPath 1 isConnectedS³' one x))

-- (b) translations are equivalences
isEquiv-lmul : (a : S³') → isEquiv (a ⋆_)
isEquiv-lmul = propElimS³' (λ a → isEquiv (a ⋆_)) (λ _ → isPropIsEquiv _)
  (subst isEquiv (sym (funExt µ-lUnit)) (idIsEquiv _))

isEquiv-rmul : (a : S³') → isEquiv (_⋆ a)
isEquiv-rmul = propElimS³' (λ a → isEquiv (_⋆ a)) (λ _ → isPropIsEquiv _)
  (subst isEquiv (sym (funExt µ-rUnit)) (idIsEquiv _))
