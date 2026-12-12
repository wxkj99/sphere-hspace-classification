{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionLocalLoopCoordinates where

-- The dependent cochain decoder is the specified pointwise finite EM
-- decoder after actual loop/section transposition.  This is equality of
-- whole pointed maps before set truncation, including coefficient zero.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionWhiteheadSectionLayers as Layers
import Hopf.StableRecognitionLocalCohomology as Local

module Sections (B : Type) where
  map : {X Y : B → Pointed₀} → ((b : B) → X b →∙ Y b)
    → Πᵘ∙ B X →∙ Πᵘ∙ B Y
  fst (map f) x b = fst (f b) (x b)
  snd (map f) i b = snd (f b) i

  composition : {X Y Z : B → Pointed₀}
    (f : (b : B) → Y b →∙ Z b) (g : (b : B) → X b →∙ Y b)
    → map (λ b → f b ∘∙ g b) ≡ map f ∘∙ map g
  composition f g = refl

  loop : {X Y : B → Pointed₀} (f : (b : B) → X b →∙ Y b)
    → ≃∙map (Layers.section-loop B Y) ∘∙ Ω→ (map f)
      ≡ map (λ b → Ω→ (f b)) ∘∙ ≃∙map (Layers.section-loop B X)
  loop f = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousPath _ _))
    (funExt λ p → funExt λ b →
      cong-∙∙ (λ s → s b) (sym (snd (map f)))
        (cong (fst (map f)) p) (snd (map f)))

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module H = Local.At B C
    module S = Sections B

    family : ℕ → B → Pointed₀
    family q b = EM∙ (C b) q

    transpose : (a q : ℕ)
      → (Ω^ a) (H.Cochains (Height.height a q))
        →∙ Πᵘ∙ B (λ b → (Ω^ a) (family (Height.height a q) b))
    transpose a q = ≃∙map (Layers.section-loops a B (family (Height.height a q)))

    pointwise : (a q : ℕ)
      → Πᵘ∙ B (λ b → (Ω^ a) (family (Height.height a q) b)) →∙ H.Cochains q
    pointwise a q = S.map (λ b → ≃∙map (Layers.em-loops (C b) a q))

    step : (q : ℕ) → ≃∙map (H.step q)
      ≡ S.map (λ b → ≃∙map (Layers.em-step (C b) q))
        ∘∙ ≃∙map (Layers.section-loop B (family (suc q)))
    step q = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousEM {G = C b} q)) refl

  coordinates : (a q : ℕ)
    → ≃∙map (H.coordinates∙ a q) ≡ pointwise a q ∘∙ transpose a q
  coordinates zero q = →∙Homogeneous≡
    (isHomogeneousPi (λ b → isHomogeneousEM {G = C b} q)) refl
  coordinates (suc a) q =
    cong (≃∙map (H.step q) ∘∙_) (cong Ω→ (coordinates a (suc q)))
    ∙ cong (≃∙map (H.step q) ∘∙_) (Ω→∘∙ (pointwise a (suc q)) (transpose a (suc q)))
    ∙ sym (∘∙-assoc (≃∙map (H.step q)) (Ω→ (pointwise a (suc q))) (Ω→ (transpose a (suc q))))
    ∙ cong (λ h → (h ∘∙ Ω→ (pointwise a (suc q))) ∘∙ Ω→ (transpose a (suc q))) (step q)
    ∙ cong (_∘∙ Ω→ (transpose a (suc q)))
      (∘∙-assoc (S.map (λ b → ≃∙map (Layers.em-step (C b) q)))
        (≃∙map (Layers.section-loop B (family (suc q)))) (Ω→ (pointwise a (suc q))))
    ∙ cong (λ h → (S.map (λ b → ≃∙map (Layers.em-step (C b) q)) ∘∙ h)
        ∘∙ Ω→ (transpose a (suc q)))
      (S.loop (λ b → ≃∙map (Layers.em-loops (C b) a (suc q))))
    ∙ cong (_∘∙ Ω→ (transpose a (suc q)))
      (sym (∘∙-assoc (S.map (λ b → ≃∙map (Layers.em-step (C b) q)))
        (S.map (λ b → Ω→ (≃∙map (Layers.em-loops (C b) a (suc q)))))
        (≃∙map (Layers.section-loop B (λ b → (Ω^ a) (family (Height.height a (suc q)) b))))))
    ∙ cong (λ h → (h ∘∙ ≃∙map (Layers.section-loop B
        (λ b → (Ω^ a) (family (Height.height a (suc q)) b)))) ∘∙ Ω→ (transpose a (suc q)))
      (sym (S.composition (λ b → ≃∙map (Layers.em-step (C b) q))
        (λ b → Ω→ (≃∙map (Layers.em-loops (C b) a (suc q))))))
    ∙ ∘∙-assoc (pointwise (suc a) q)
        (≃∙map (Layers.section-loop B (λ b → (Ω^ a) (family (Height.height a (suc q)) b))))
        (Ω→ (transpose a (suc q)))

  value : (a q : ℕ) (x : typ ((Ω^ a) (H.Cochains (Height.height a q)))) (b : B)
    → fst (fst (H.coordinates∙ a q)) x b
      ≡ fst (fst (Layers.em-loops (C b) a q))
          (fst (fst (Layers.section-loops a B (family (Height.height a q)))) x b)
  value a q x b = cong (λ h → fst h x b) (coordinates a q)

  coefficient-value : (a q : ℕ) (x : typ ((Ω^ (suc a)) (H.Cochains (Height.height (suc a) q))))
    → Iso.fun (fst (H.coefficientGroupIso a q)) ST.∣ x ∣₂
      ≡ ST.∣ (λ b → fst (fst (Layers.em-loops (C b) (suc a) q))
          (fst (fst (Layers.section-loops (suc a) B (family (Height.height (suc a) q)))) x b)) ∣₂
  coefficient-value a q x = cong ST.∣_∣₂ (funExt (value (suc a) q x))
