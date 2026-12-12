{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionSmashConnectivity where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.HITs.SmashProduct.Base using (_⋀_; _⋀∙_; SmashAdjIso)
open import Cubical.Homotopy.Connected using (isConnected)
import Cubical.HITs.Truncation as Tr
import Hopf.BoundedKunnethConnectivity as Mapping
import Hopf.StableRecognitionWhiteheadLifting as Lifting

-- The proof uses the actual smash adjunction and the checked decrease
-- of mapping-space truncation under a connected pointed source.
smash-maps-contractible : (a b : ℕ) (A B Z : Pointed₀)
  → isConnected (suc a) (typ A)
  → isConnected (suc b) (typ B)
  → isOfHLevel (suc (a + b)) (typ Z)
  → isContr ((A ⋀∙ B) →∙ Z)
smash-maps-contractible a b A B Z hA hB hZ =
  isOfHLevelRetractFromIso 0 SmashAdjIso
    (Lifting.connected-truncated-maps A (B →∙ Z ∙) a hA
      (Mapping.pointed-maps-truncated (suc a) b B Z hB hZ))

smash-connected : (a b : ℕ) (A B : Pointed₀)
  → isConnected (suc a) (typ A)
  → isConnected (suc b) (typ B)
  → isConnected (suc (a + b)) (A ⋀ B)
smash-connected a b A B hA hB = Tr.∣ pt S ∣ₕ , Tr.elim
  (λ z → isOfHLevelPath (suc (a + b))
    (Tr.isOfHLevelTrunc (suc (a + b))) _ z)
  (λ x → sym (funExt⁻ (cong fst null-unit) x))
  where
  S : Pointed₀
  S = A ⋀∙ B

  Z : Pointed₀
  Z = Tr.∥ typ S ∥ (suc (a + b)) , Tr.∣ pt S ∣ₕ

  unit constant : S →∙ Z
  unit = Tr.∣_∣ₕ , refl
  constant = (λ _ → pt Z) , refl

  null-unit : unit ≡ constant
  null-unit = isContr→isProp
    (smash-maps-contractible a b A B Z hA hB
      (Tr.isOfHLevelTrunc (suc (a + b)))) unit constant

