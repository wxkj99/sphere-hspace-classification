{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionLocalCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws using (cong-∙)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroup→Group; makeAbGroup)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω≃∙; Ω→pres∙)
open import Cubical.Homotopy.Group.Base using (π; πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
  using (_+ₖ_; -ₖ_; assocₖ; rUnitₖ; rCancelₖ; commₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (Iso-EM-ΩEM+1; EM→ΩEM+1; ΩEM+1→EM; ΩEM+1→EM-refl;
         ΩEM+1→EM-hom)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping

-- The coefficient group is an actual dependent family.  In particular,
-- this construction does not assume trivial monodromy or choose a basis.
module At (B : Type) (C : B → AbGroup ℓ-zero) where
  Cochains : ℕ → Pointed₀
  Cochains q = Πᵘ∙ B (λ b → EM∙ (C b) q)

  H : ℕ → Type
  H q = ST.∥ typ (Cochains q) ∥₂

  add : (q : ℕ) → typ (Cochains q) → typ (Cochains q) → typ (Cochains q)
  add q f g b = _+ₖ_ {G = C b} {n = q} (f b) (g b)

  negate : (q : ℕ) → typ (Cochains q) → typ (Cochains q)
  negate q f b = -ₖ_ {G = C b} {n = q} (f b)

  zeroH : (q : ℕ) → H q
  zeroH q = ST.∣ pt (Cochains q) ∣₂

  addH : (q : ℕ) → H q → H q → H q
  addH q = ST.rec2 ST.squash₂ (λ f g → ST.∣ add q f g ∣₂)

  negateH : (q : ℕ) → H q → H q
  negateH q = ST.map (negate q)

  group : (q : ℕ) → AbGroup ℓ-zero
  group q = makeAbGroup (zeroH q) (addH q) (negateH q) ST.squash₂
    (ST.elim3 (λ _ _ _ → ST.isSetPathImplicit) (λ f g h →
      cong ST.∣_∣₂ (funExt λ b → assocₖ q (f b) (g b) (h b))))
    (ST.elim (λ _ → ST.isSetPathImplicit) (λ f →
      cong ST.∣_∣₂ (funExt λ b → rUnitₖ q (f b))))
    (ST.elim (λ _ → ST.isSetPathImplicit) (λ f →
      cong ST.∣_∣₂ (funExt λ b → rCancelₖ q (f b))))
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit) (λ f g →
      cong ST.∣_∣₂ (funExt λ b → commₖ q (f b) (g b))))

  -- Decode a loop at each fiber.  Pointedness and both inverse laws are
  -- inherited from the specified EM loop equivalence, including q = 0.
  stepIso : (q : ℕ) → Iso (typ (Ω (Cochains (suc q)))) (typ (Cochains q))
  Iso.fun (stepIso q) p b = ΩEM+1→EM {G = C b} q (λ i → p i b)
  Iso.inv (stepIso q) f i b = EM→ΩEM+1 {G = C b} q (f b) i
  Iso.sec (stepIso q) f i b = Iso.ret (Iso-EM-ΩEM+1 q) (f b) i
  Iso.ret (stepIso q) p i j b = Iso.sec (Iso-EM-ΩEM+1 q) (λ k → p k b) i j

  step : (q : ℕ) → Ω (Cochains (suc q)) ≃∙ Cochains q
  step q = isoToEquiv (stepIso q) , funExt (λ b → ΩEM+1→EM-refl {G = C b} q)

  coordinates∙ : (a q : ℕ)
    → (Ω^ a) (Cochains (Mapping.height a q)) ≃∙ Cochains q
  coordinates∙ zero q = idEquiv _ , refl
  coordinates∙ (suc a) q = compEquiv∙ (Ω≃∙ (coordinates∙ a (suc q))) (step q)

  coordinates : (a q : ℕ) → Iso (π a (Cochains (Mapping.height a q))) (H q)
  coordinates a q = ST.setTruncIso (equivToIso (fst (coordinates∙ a q)))

  step-add : (q : ℕ) (p r : typ (Ω (Cochains (suc q))))
    → Iso.fun (stepIso q) (p ∙ r)
      ≡ add q (Iso.fun (stepIso q) p) (Iso.fun (stepIso q) r)
  step-add q p r = funExt λ b →
    cong (ΩEM+1→EM q) (cong-∙ (λ f → f b) p r)
    ∙ ΩEM+1→EM-hom q (λ i → p i b) (λ i → r i b)

  coordinates-add : (a q : ℕ)
    (p r : typ ((Ω^ (suc a)) (Cochains (Mapping.height (suc a) q))))
    → fst (fst (coordinates∙ (suc a) q)) (p ∙ r)
      ≡ add q (fst (fst (coordinates∙ (suc a) q)) p)
        (fst (fst (coordinates∙ (suc a) q)) r)
  coordinates-add a q p r =
    cong (Iso.fun (stepIso q))
      (Ω→pres∙ (≃∙map (coordinates∙ a (suc q))) p r)
    ∙ step-add q (fst (Ω→ (≃∙map (coordinates∙ a (suc q)))) p)
      (fst (Ω→ (≃∙map (coordinates∙ a (suc q)))) r)

  coefficientGroupIso : (a q : ℕ)
    → GroupIso (πGr a (Cochains (Mapping.height (suc a) q)))
      (AbGroup→Group (group q))
  fst (coefficientGroupIso a q) = coordinates (suc a) q
  snd (coefficientGroupIso a q) = makeIsGroupHom
    (ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ p r → cong ST.∣_∣₂ (coordinates-add a q p r)))

  coefficientGroupIso-sum : (a q : ℕ)
    → GroupIso (πGr a (Cochains (suc a + q))) (AbGroup→Group (group q))
  coefficientGroupIso-sum a q = subst
    (λ m → GroupIso (πGr a (Cochains m)) (AbGroup→Group (group q)))
    (Mapping.height-sum (suc a) q) (coefficientGroupIso a q)
