{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalSumCoordinates where

-- The literal-sum Local GroupIso is compared with the SAME finite
-- decoder after the displayed pointwise EM cast.  This also supplies
-- the general transported-coordinate formula used in degree changes.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (π; πGr)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLongRelativeLES as Loops
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Transport

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C
    module T = Transport.At B C

  loops-cast-refl : (k H : ℕ)
    → Ω^→ k (T.cast (refl {x = H})) ≡ id∙ ((Ω^ k) (L.Cochains H))
  loops-cast-refl k H = cong (Ω^→ k) (T.cast-refl H)
    ∙ Loops.loops-identity k (L.Cochains H)

  opaque
    native : (k q : ℕ) (x : π k (L.Cochains (Mapping.height k q)))
      → T.value k q (Mapping.height k q) refl x ≡ Iso.fun (L.coordinates k q) x
    native k q = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (cong (fst (≃∙map (L.coordinates∙ k q)))
        (funExt⁻ (cong fst (loops-cast-refl k (Mapping.height k q))) p)))

  transported-coordinate : (a q H : ℕ) → Mapping.height (suc a) q ≡ H
    → GroupIso (πGr a (L.Cochains H)) (AbGroup→Group (L.group q))
  transported-coordinate a q H e = subst
    (λ h → GroupIso (πGr a (L.Cochains h)) (AbGroup→Group (L.group q)))
    e (L.coefficientGroupIso a q)

  opaque
    transported-value : (a q : ℕ) {H : ℕ} (e : Mapping.height (suc a) q ≡ H)
      (x : π (suc a) (L.Cochains H))
      → Iso.fun (fst (transported-coordinate a q H e)) x
        ≡ T.value (suc a) q H (sym e) x
    transported-value a q = J
      (λ H e → (x : π (suc a) (L.Cochains H))
        → Iso.fun (fst (transported-coordinate a q H e)) x
          ≡ T.value (suc a) q H (sym e) x)
      (λ x → cong (λ coordinate → Iso.fun (fst coordinate) x)
        (transportRefl (L.coefficientGroupIso a q)) ∙ sym (native (suc a) q x))

    sum-value : (a q : ℕ) (x : π (suc a) (L.Cochains (suc a + q)))
      → Iso.fun (fst (L.coefficientGroupIso-sum a q)) x
        ≡ T.value (suc a) q (suc a + q) (sym (Mapping.height-sum (suc a) q)) x
    sum-value a q = transported-value a q (Mapping.height-sum (suc a) q)
