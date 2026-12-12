{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionLocalCohomologyNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (rUnit; cong-∙∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^→; Ω→; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (inducedFun-EM; inducedFun-EM0ₖ; inducedFun-EM-pres+ₖ;
    Iso-EM-ΩEM+1; EM→ΩEM+1; ΩEM+1→EM; EMFun-EM→ΩEM+1; isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCohomology as Local

em-map : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (q : ℕ)
  → EM∙ C q →∙ EM∙ D q
em-map {C} {D} φ q = inducedFun-EM {G' = C} {H' = D} φ q , inducedFun-EM0ₖ {G' = C} {H' = D} {ϕ = φ} q

-- Naturality of the actual inverse EM loop decoder.  The degree-zero
-- case uses the homomorphism's zero proof, not a definitional zero law.
abstract
  decoder-natural : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (q : ℕ)
    (p : typ (Ω (EM∙ C (suc q))))
    → ΩEM+1→EM {G = D} q (fst (Ω→ (em-map φ (suc q))) p)
      ≡ inducedFun-EM {G' = C} {H' = D} φ q (ΩEM+1→EM {G = C} q p)
  decoder-natural {C} {D} φ zero p =
    cong (ΩEM+1→EM {G = D} zero)
      (sym (rUnit (cong (inducedFun-EM {G' = C} {H' = D} φ 1) p)))
    ∙ isoFunInjective (Iso-EM-ΩEM+1 {G = D} zero)
      (ΩEM+1→EM {G = D} zero (cong (inducedFun-EM {G' = C} {H' = D} φ 1) p))
      (inducedFun-EM {G' = C} {H' = D} φ zero (ΩEM+1→EM {G = C} zero p))
      (Iso.sec (Iso-EM-ΩEM+1 {G = D} zero) (cong (inducedFun-EM {G' = C} {H' = D} φ 1) p)
      ∙ sym (EMFun-EM→ΩEM+1 {G = C} {H = D} {ϕ = φ} zero (ΩEM+1→EM {G = C} zero p)
        ∙ cong (cong (inducedFun-EM {G' = C} {H' = D} φ 1)) (Iso.sec (Iso-EM-ΩEM+1 {G = C} zero) p)))
  decoder-natural {C} {D} φ (suc q) p =
    cong (ΩEM+1→EM {G = D} (suc q))
      (sym (rUnit (cong (inducedFun-EM {G' = C} {H' = D} φ (suc (suc q))) p)))
    ∙ isoFunInjective (Iso-EM-ΩEM+1 {G = D} (suc q))
      (ΩEM+1→EM {G = D} (suc q) (cong (inducedFun-EM {G' = C} {H' = D} φ (suc (suc q))) p))
      (inducedFun-EM {G' = C} {H' = D} φ (suc q) (ΩEM+1→EM {G = C} (suc q) p))
      (Iso.sec (Iso-EM-ΩEM+1 {G = D} (suc q))
          (cong (inducedFun-EM {G' = C} {H' = D} φ (suc (suc q))) p)
      ∙ sym (EMFun-EM→ΩEM+1 {G = C} {H = D} {ϕ = φ} (suc q)
          (ΩEM+1→EM {G = C} (suc q) p)
        ∙ cong (cong (inducedFun-EM {G' = C} {H' = D} φ (suc (suc q))))
          (Iso.sec (Iso-EM-ΩEM+1 {G = C} (suc q)) p)))

module FamilyMap (B B' : Type) (C : B → AbGroup ℓ-zero) (D : B' → AbGroup ℓ-zero)
  (base : B' → B) (φ : (b : B') → AbGroupHom (C (base b)) (D b)) where
  module S = Local.At B C
  module T = Local.At B' D

  cochains : (q : ℕ) → S.Cochains q →∙ T.Cochains q
  fst (cochains q) s b = inducedFun-EM {G' = C (base b)} {H' = D b} (φ b) q (s (base b))
  snd (cochains q) i b = inducedFun-EM0ₖ {G' = C (base b)} {H' = D b} {ϕ = φ b} q i

  cohomology : (q : ℕ) → AbGroupHom (S.group q) (T.group q)
  fst (cohomology q) = ST.map (fst (cochains q))
  snd (cohomology q) = makeIsGroupHom
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ s t →
      cong ST.∣_∣₂ (funExt λ b → inducedFun-EM-pres+ₖ {G' = C (base b)} {H' = D b} (φ b) q (s (base b)) (t (base b)))))

  abstract
    step-natural : (q : ℕ)
      → ≃∙map (T.step q) ∘∙ Ω→ (cochains (suc q))
        ≡ cochains q ∘∙ ≃∙map (S.step q)
    step-natural q = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousEM {G = D b} q))
      (funExt λ p → funExt λ b →
        cong (ΩEM+1→EM {G = D b} q)
          (cong-∙∙ (λ s → s b) (sym (snd (cochains (suc q))))
            (cong (fst (cochains (suc q))) p) (snd (cochains (suc q))))
        ∙ decoder-natural {C = C (base b)} {D = D b} (φ b) q (λ i → p i (base b)))

  abstract
    coordinates-natural∙ : (a q : ℕ)
      → ≃∙map (T.coordinates∙ a q) ∘∙ Ω^→ a (cochains (Mapping.height a q))
        ≡ cochains q ∘∙ ≃∙map (S.coordinates∙ a q)
    coordinates-natural∙ zero q = ∘∙-idʳ (cochains q) ∙ sym (∘∙-idˡ (cochains q))
    coordinates-natural∙ (suc a) q =
        ∘∙-assoc (≃∙map (T.step q))
          (Ω→ (≃∙map (T.coordinates∙ a (suc q))))
          (Ω→ (Ω^→ a (cochains (Mapping.height a (suc q)))))
      ∙ cong (≃∙map (T.step q) ∘∙_)
          (sym (Ω→∘∙ (≃∙map (T.coordinates∙ a (suc q)))
            (Ω^→ a (cochains (Mapping.height a (suc q)))))
          ∙ cong Ω→ (coordinates-natural∙ a (suc q))
          ∙ Ω→∘∙ (cochains (suc q)) (≃∙map (S.coordinates∙ a (suc q))))
      ∙ sym (∘∙-assoc (≃∙map (T.step q)) (Ω→ (cochains (suc q)))
          (Ω→ (≃∙map (S.coordinates∙ a (suc q)))))
      ∙ cong (_∘∙ Ω→ (≃∙map (S.coordinates∙ a (suc q)))) (step-natural q)
      ∙ ∘∙-assoc (cochains q) (≃∙map (S.step q))
          (Ω→ (≃∙map (S.coordinates∙ a (suc q))))

  abstract
    coefficient-natural : (a q : ℕ) (x : π (suc a) (S.Cochains (Mapping.height (suc a) q)))
      → Iso.fun (fst (T.coefficientGroupIso a q))
          (fst (πHom a (cochains (Mapping.height (suc a) q))) x)
        ≡ fst (cohomology q) (Iso.fun (fst (S.coefficientGroupIso a q)) x)
    coefficient-natural a q = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (coordinates-natural∙ (suc a) q)) p))

  -- Transport both specified coordinates along the same finite degree
  -- equality.  The complete naturality predicate is transported with
  -- them, so no equality between unrelated decoder choices is assumed.
  coefficient-sum-natural : (a q : ℕ) (x : π (suc a) (S.Cochains (suc a + q)))
    → Iso.fun (fst (T.coefficientGroupIso-sum a q))
        (fst (πHom a (cochains (suc a + q))) x)
      ≡ fst (cohomology q) (Iso.fun (fst (S.coefficientGroupIso-sum a q)) x)
  coefficient-sum-natural a q = transport
    (λ i → (x : π (suc a) (S.Cochains (degree i)))
      → Iso.fun (fst (target-coordinate i)) (fst (πHom a (cochains (degree i))) x)
        ≡ fst (cohomology q) (Iso.fun (fst (source-coordinate i)) x))
    (coefficient-natural a q)
    where
    degree : Mapping.height (suc a) q ≡ suc a + q
    degree = Mapping.height-sum (suc a) q

    source-coordinate : PathP
      (λ i → GroupIso (πGr a (S.Cochains (degree i))) (AbGroup→Group (S.group q)))
      (S.coefficientGroupIso a q) (S.coefficientGroupIso-sum a q)
    source-coordinate = subst-filler
      (λ m → GroupIso (πGr a (S.Cochains m)) (AbGroup→Group (S.group q)))
      degree (S.coefficientGroupIso a q)

    target-coordinate : PathP
      (λ i → GroupIso (πGr a (T.Cochains (degree i))) (AbGroup→Group (T.group q)))
      (T.coefficientGroupIso a q) (T.coefficientGroupIso-sum a q)
    target-coordinate = subst-filler
      (λ m → GroupIso (πGr a (T.Cochains m)) (AbGroup→Group (T.group q)))
      degree (T.coefficientGroupIso a q)
