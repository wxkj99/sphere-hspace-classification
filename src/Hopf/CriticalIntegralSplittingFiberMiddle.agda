{-# OPTIONS --safe #-}
module Hopf.CriticalIntegralSplittingFiberMiddle where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (_≃_; compEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; compIso; isoToEquiv)
open import Cubical.Data.Sigma using (_×_; Σ-assoc-Iso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω≃∙)
import Cubical.HITs.SetTruncation as ST
open import Hopf.FiberNullSplitting using (product-loop; product-iso)

module Coordinates (X Y Z : Pointed₀) (P A B : Type) (e : X ≃∙ (Y ×∙ Z))
  (f : Iso (typ (Ω Y)) (P × A)) (g : Iso (typ (Ω Z)) B) where
  opaque
    equivalence : typ (Ω X) ≃ (P × (A × B))
    equivalence = compEquiv (fst (Ω≃∙ e))
      (isoToEquiv (compIso (product-loop Y Z)
        (compIso (product-iso f g) Σ-assoc-Iso)))

  middle-map : typ (Ω X) → A
  middle-map q = fst (snd (fst equivalence q))

  middle-class-value : ST.∥ (typ (Ω X) → A) ∥₂
  middle-class-value = ST.∣ middle-map ∣₂

  opaque
    unfolding equivalence
    first-value : (q : typ (Ω X))
      → fst (fst equivalence q) ≡ fst (Iso.fun f (cong fst (fst (Ω→ (≃∙map e)) q)))
    first-value q = refl

    middle-value : (q : typ (Ω X))
      → middle-map q ≡ snd (Iso.fun f (cong fst (fst (Ω→ (≃∙map e)) q)))
    middle-value q = refl

    last-value : (q : typ (Ω X))
      → snd (snd (fst equivalence q)) ≡ Iso.fun g (cong snd (fst (Ω→ (≃∙map e)) q))
    last-value q = refl

  opaque
    middle-class : Path ST.∥ (typ (Ω X) → A) ∥₂
      ST.∣ (λ q → fst (snd (fst equivalence q))) ∣₂ middle-class-value
    middle-class = refl

    middle-pull : (W : Type) (r : W → typ (Ω X)) (q : W → typ (Ω Y))
      → ((w : W) → cong fst (fst (Ω→ (≃∙map e)) (r w)) ≡ q w)
      → Path ST.∥ (W → A) ∥₂
        (ST.map (λ (a : typ (Ω X) → A) (w : W) → a (r w)) middle-class-value)
        ST.∣ (λ w → snd (Iso.fun f (q w))) ∣₂
    middle-pull W r q path = cong ST.∣_∣₂ (funExt λ w → middle-value (r w)
      ∙ cong (λ t → snd (Iso.fun f t)) (path w))
