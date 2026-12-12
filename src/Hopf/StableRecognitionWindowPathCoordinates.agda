{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionWindowPathCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Algebra.Ring
open import Cubical.Algebra.Module
import Cubical.HITs.SetQuotients as SQ
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionWindowMapComposition as Composition

-- Index equalities are realized as genuine window maps.  Their
-- quotient action agrees with the corresponding module transport.
module Over {ℓ : Level} (R : Ring ℓ) where

  map : {W V : Window {R = R}} → W ≡ V → WindowMap W V
  map {W} = J (λ V _ → WindowMap W V) (Composition.identity W)

  map-refl : (W : Window {R = R}) → map (refl {x = W}) ≡ Composition.identity W
  map-refl W = JRefl (λ V _ → WindowMap W V) (Composition.identity W)

  equivalence : {W V : Window {R = R}} (p : W ≡ V) → Composition.IsEquivalence (map p)
  equivalence {W} = J (λ V p → Composition.IsEquivalence (map p))
    (subst Composition.IsEquivalence (sym (map-refl W)) (Composition.identity-equivalence W))

  center-value : {W V : Window {R = R}} (p : W ≡ V) (x : fst (Window.center W))
    → fst (WindowMap.center-map (map p)) x
      ≡ fst (LinearIso.forward (path-iso (cong Window.center p))) x
  center-value {W} = J
    (λ V p → (x : fst (Window.center W))
      → fst (WindowMap.center-map (map p)) x
        ≡ fst (LinearIso.forward (path-iso (cong Window.center p))) x)
    (λ x → cong (λ f → fst (WindowMap.center-map f) x) (map-refl W)
      ∙ sym (cong (λ e → fst (LinearIso.forward e) x)
        (path-iso-refl (Window.center W))))

  upper-value : {W V : Window {R = R}} (p : W ≡ V) (x : fst (Window.upper W))
    → fst (WindowMap.upper-map (map p)) x
      ≡ fst (LinearIso.forward (path-iso (cong Window.upper p))) x
  upper-value {W} = J
    (λ V p → (x : fst (Window.upper W))
      → fst (WindowMap.upper-map (map p)) x
        ≡ fst (LinearIso.forward (path-iso (cong Window.upper p))) x)
    (λ x → cong (λ f → fst (WindowMap.upper-map f) x) (map-refl W)
      ∙ sym (cong (λ e → fst (LinearIso.forward e) x)
        (path-iso-refl (Window.upper W))))

  lower-value : {W V : Window {R = R}} (p : W ≡ V) (x : fst (Window.lower W))
    → fst (WindowMap.lower-map (map p)) x
      ≡ fst (LinearIso.forward (path-iso (cong Window.lower p))) x
  lower-value {W} = J
    (λ V p → (x : fst (Window.lower W))
      → fst (WindowMap.lower-map (map p)) x
        ≡ fst (LinearIso.forward (path-iso (cong Window.lower p))) x)
    (λ x → cong (λ f → fst (WindowMap.lower-map f) x) (map-refl W)
      ∙ sym (cong (λ e → fst (LinearIso.forward e) x)
        (path-iso-refl (Window.lower W))))

  private
    identity-homology : (W : Window {R = R}) (x : Homology.H W)
      → fst (InducedWindow.homology-map (Composition.identity W)) x ≡ x
    identity-homology W = SQ.elimProp (λ _ → SQ.squash/ _ _)
      (λ x → cong (Homology.cycle-class W) (Homology.Cycles.cycle-path W refl))

  homology-value : {W V : Window {R = R}} (p : W ≡ V) (x : Homology.H W)
    → fst (InducedWindow.homology-map (map p)) x
      ≡ fst (LinearIso.forward (path-iso (cong Homology.H-module p))) x
  homology-value {W} = J
    (λ V p → (x : Homology.H W)
      → fst (InducedWindow.homology-map (map p)) x
        ≡ fst (LinearIso.forward (path-iso (cong Homology.H-module p))) x)
    (λ x → cong (λ f → fst (InducedWindow.homology-map f) x) (map-refl W)
      ∙ identity-homology W x
      ∙ sym (cong (λ e → fst (LinearIso.forward e) x)
        (path-iso-refl (Homology.H-module W))))

  compose-value : {W V T : Window {R = R}}
    (f : WindowMap W V) (g : WindowMap V T) (x : Homology.H W)
    → fst (InducedWindow.homology-map (Composition.compose f g)) x
      ≡ fst (InducedWindow.homology-map g) (fst (InducedWindow.homology-map f) x)
  compose-value {T = T} f g = SQ.elimProp (λ _ → SQ.squash/ _ _)
    (λ x → cong (Homology.cycle-class T) (Homology.Cycles.cycle-path T refl))
