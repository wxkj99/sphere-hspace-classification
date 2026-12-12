{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingCoefficientTransport where

-- The actual Mapping coefficient decoder at an explicitly cast high
-- degree.  Changing a natural-number index is compared with the full
-- original pi transport, not with an unproved coordinate convention.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; isSetℕ)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Loopspace using (Ω^→)
open import Cubical.Homotopy.Group.Base using (π)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionBorelMappingCupSelected as Cast

module At (A : Type) where
  private
    module M = Mapping.At A
    module C = Cast.At A

  value : (k q H : ℕ) → H ≡ Mapping.height k q
    → π k (Mapping.Mapping A H) → Cohomology.coHom q ℤ/2 A
  value k q H degree x = Iso.fun (M.coordinates k q)
    (ST.map (fst (Ω^→ k (C.cast degree))) x)

  same-degree : (k q H : ℕ) (p t : H ≡ Mapping.height k q)
    (x : π k (Mapping.Mapping A H)) → value k q H p x ≡ value k q H t x
  same-degree k q H p t x = cong (λ e → value k q H e x) (isSetℕ _ _ p t)

  native : (k q : ℕ) (x : π k (Mapping.Mapping A (Mapping.height k q)))
    → value k q (Mapping.height k q) refl x ≡ Iso.fun (M.coordinates k q) x
  native k q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (cong (fst (≃∙map (M.coordinates∙ k q)))
      (funExt⁻ (cong fst (C.loops-cast-refl k (Mapping.height k q))) p)))

  cast-value : (k q H U : ℕ) (first : H ≡ U) (second : U ≡ Mapping.height k q)
    (x : π k (Mapping.Mapping A H))
    → value k q U second (ST.map (fst (Ω^→ k (C.cast first))) x)
      ≡ value k q H (first ∙ second) x
  cast-value k q H U first second = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (cong (fst (≃∙map (M.coordinates∙ k q)))
      (funExt⁻ (cong fst (C.loops-cast-compose k first second)) p)))

  index : (k q H : ℕ) (first : H ≡ Mapping.height k q)
    {l : ℕ} (e : k ≡ l) (second : H ≡ Mapping.height l q)
    (x : π k (Mapping.Mapping A H))
    → value l q H second (subst (λ n → π n (Mapping.Mapping A H)) e x)
      ≡ value k q H first x
  index k q H first = J
    (λ l e → (second : H ≡ Mapping.height l q)
      (x : π k (Mapping.Mapping A H))
      → value l q H second (subst (λ n → π n (Mapping.Mapping A H)) e x)
        ≡ value k q H first x)
    (λ second x → cong (value k q H second) (transportRefl x)
      ∙ same-degree k q H second first x)
