{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionEMLoopCoefficient where

-- The actual finite EM loop decoder, ending in EM(C,0)=C, gives a
-- specified coefficient GroupIso. Its naturality includes the degree
-- zero EM functor and retains all finite degree transports.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom; AbGroup→Group)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (makeIsGroupHom)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→pres∙; Ω→∘∙)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure using (_+ₖ_)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM; ΩEM+1→EM-hom; isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionLocalCohomologyNaturality as Natural

private
  step-natural : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (q : ℕ)
    → ≃∙map (Layers.em-step D q) ∘∙ Ω→ (Natural.em-map φ (suc q))
      ≡ Natural.em-map φ q ∘∙ ≃∙map (Layers.em-step C q)
  step-natural {D = D} φ q = →∙Homogeneous≡ (isHomogeneousEM {G = D} q)
    (funExt (Natural.decoder-natural φ q))

coordinates-natural : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (a q : ℕ)
  → ≃∙map (Layers.em-loops D a q) ∘∙ Ω^→ a (Natural.em-map φ (Height.height a q))
    ≡ Natural.em-map φ q ∘∙ ≃∙map (Layers.em-loops C a q)
coordinates-natural φ zero q = ∘∙-idʳ (Natural.em-map φ q)
  ∙ sym (∘∙-idˡ (Natural.em-map φ q))
coordinates-natural {C} {D} φ (suc a) q =
  ∘∙-assoc (≃∙map (Layers.em-step D q))
    (Ω→ (≃∙map (Layers.em-loops D a (suc q))))
    (Ω→ (Ω^→ a (Natural.em-map φ (Height.height a (suc q)))))
  ∙ cong (≃∙map (Layers.em-step D q) ∘∙_)
      (sym (Ω→∘∙ (≃∙map (Layers.em-loops D a (suc q)))
        (Ω^→ a (Natural.em-map φ (Height.height a (suc q)))))
        ∙ cong Ω→ (coordinates-natural φ a (suc q))
        ∙ Ω→∘∙ (Natural.em-map φ (suc q)) (≃∙map (Layers.em-loops C a (suc q))))
  ∙ sym (∘∙-assoc (≃∙map (Layers.em-step D q)) (Ω→ (Natural.em-map φ (suc q)))
      (Ω→ (≃∙map (Layers.em-loops C a (suc q)))))
  ∙ cong (_∘∙ Ω→ (≃∙map (Layers.em-loops C a (suc q)))) (step-natural φ q)
  ∙ ∘∙-assoc (Natural.em-map φ q) (≃∙map (Layers.em-step C q))
      (Ω→ (≃∙map (Layers.em-loops C a (suc q))))

coordinates-add : (C : AbGroup ℓ-zero) (a q : ℕ)
  (p r : typ ((Ω^ (suc a)) (EM∙ C (Height.height (suc a) q))))
  → fst (fst (Layers.em-loops C (suc a) q)) (p ∙ r)
    ≡ _+ₖ_ {G = C} {n = q}
        (fst (fst (Layers.em-loops C (suc a) q)) p)
        (fst (fst (Layers.em-loops C (suc a) q)) r)
coordinates-add C a q p r = cong (ΩEM+1→EM {G = C} q)
  (Ω→pres∙ (≃∙map (Layers.em-loops C a (suc q))) p r)
  ∙ ΩEM+1→EM-hom {G = C} q
    (fst (Ω→ (≃∙map (Layers.em-loops C a (suc q)))) p)
    (fst (Ω→ (≃∙map (Layers.em-loops C a (suc q)))) r)

coefficient : (C : AbGroup ℓ-zero) (a : ℕ)
  → GroupIso (πGr a (EM∙ C (Height.height (suc a) zero))) (AbGroup→Group C)
fst (coefficient C a) = compIso
  (ST.setTruncIso (equivToIso (fst (Layers.em-loops C (suc a) zero))))
  (ST.setTruncIdempotentIso (AbGroupStr.is-set (snd C)))
snd (coefficient C a) = makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (AbGroupStr.is-set (snd C) _ _))
    (coordinates-add C a zero))

coefficient-natural : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (a : ℕ)
  (x : π (suc a) (EM∙ C (Height.height (suc a) zero)))
  → Iso.fun (fst (coefficient D a))
      (fst (πHom a (Natural.em-map φ (Height.height (suc a) zero))) x)
    ≡ fst φ (Iso.fun (fst (coefficient C a)) x)
coefficient-natural {D = D} φ a = ST.elim
  (λ _ → isProp→isSet (AbGroupStr.is-set (snd D) _ _))
  (λ p → funExt⁻ (cong fst (coordinates-natural φ (suc a) zero)) p)

degree : (a : ℕ) → Height.height (suc a) zero ≡ suc a
degree a = Height.height-sum (suc a) zero ∙ +-zero (suc a)

native : (C : AbGroup ℓ-zero) (a : ℕ)
  → GroupIso (πGr a (EM∙ C (suc a))) (AbGroup→Group C)
native C a = subst
  (λ k → GroupIso (πGr a (EM∙ C k)) (AbGroup→Group C))
  (degree a) (coefficient C a)

native-natural : {C D : AbGroup ℓ-zero} (φ : AbGroupHom C D) (a : ℕ)
  (x : π (suc a) (EM∙ C (suc a)))
  → Iso.fun (fst (native D a)) (fst (πHom a (Natural.em-map φ (suc a))) x)
    ≡ fst φ (Iso.fun (fst (native C a)) x)
native-natural {C} {D} φ a = transport
  (λ i → (x : π (suc a) (EM∙ C (degree a i)))
    → Iso.fun (fst (target-coordinate i))
        (fst (πHom a (Natural.em-map φ (degree a i))) x)
      ≡ fst φ (Iso.fun (fst (source-coordinate i)) x))
  (coefficient-natural φ a)
  where
  source-coordinate : PathP
    (λ i → GroupIso (πGr a (EM∙ C (degree a i))) (AbGroup→Group C))
    (coefficient C a) (native C a)
  source-coordinate = subst-filler
    (λ k → GroupIso (πGr a (EM∙ C k)) (AbGroup→Group C)) (degree a) (coefficient C a)

  target-coordinate : PathP
    (λ i → GroupIso (πGr a (EM∙ D (degree a i))) (AbGroup→Group D))
    (coefficient D a) (native D a)
  target-coordinate = subst-filler
    (λ k → GroupIso (πGr a (EM∙ D k)) (AbGroup→Group D)) (degree a) (coefficient D a)
