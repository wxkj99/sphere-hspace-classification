{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLoopReassociationNormalization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; flipΩPath; flipΩIso)
open import Cubical.Homotopy.Group.Base using (πGr; GrIso-πΩ-π)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLongRelativeLES as Identity

carry : {X Y : Pointed₀} → X ≡ Y → X →∙ Y
carry = subst∙ (λ X → X)

carry-loop : {X Y : Pointed₀} (p : X ≡ Y)
  → Ω→ (carry p) ≡ carry (cong Ω p)
carry-loop {X} = J (λ Y p → Ω→ (carry p) ≡ carry (cong Ω p))
  (cong Ω→ (subst∙refl (λ X → X))
   ∙ Identity.loop-identity X ∙ sym (subst∙refl (λ X → X)))

coordinate : (n : ℕ) (X : Pointed₀)
  → Reassociate.map n X ≡ carry (sym (flipΩPath {A = X} n))
coordinate zero X = sym (subst∙refl (λ X → X))
coordinate (suc n) X = cong Ω→ (coordinate n X)
  ∙ carry-loop (sym (flipΩPath {A = X} n))

opaque
  group-coordinate : (n : ℕ) (X : Pointed₀) (x : fst (πGr n (Ω X)))
    → Iso.fun (fst (Reassociate.group-coordinate n X)) x
      ≡ Iso.fun (fst (GrIso-πΩ-π {A = X} n)) x
  group-coordinate n X = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (coordinate (suc n) X)) p))
