{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPointedFamilyTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv using (idEquiv)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionLongRelativeLES as Identity

carry : {X Y : Pointed₀} → X ≡ Y → X →∙ Y
carry p = ≃∙map (Square.pointed-path-equivalence p)

carry-refl : (X : Pointed₀) → carry (refl {x = X}) ≡ id∙ X
carry-refl X = cong ≃∙map (JRefl (λ Y _ → X ≃∙ Y) (idEquiv _ , refl))

loop : {X Y : Pointed₀} (p : X ≡ Y) → Ω→ (carry p) ≡ carry (cong Ω p)
loop {X} = J (λ Y p → Ω→ (carry p) ≡ carry (cong Ω p))
  (cong Ω→ (carry-refl X) ∙ Identity.loop-identity X ∙ sym (carry-refl (Ω X)))

natural : {D : Type} (P Q : D → Pointed₀)
  (h : (d : D) → P d →∙ Q d) {d e : D} (p : d ≡ e)
  → carry (cong Q p) ∘∙ h d ≡ h e ∘∙ carry (cong P p)
natural P Q h {d} = J
  (λ e p → carry (cong Q p) ∘∙ h d ≡ h e ∘∙ carry (cong P p))
  (cong (_∘∙ h d) (carry-refl (Q d)) ∙ ∘∙-idʳ (h d)
    ∙ sym (∘∙-idˡ (h d)) ∙ cong (h d ∘∙_) (sym (carry-refl (P d))))
