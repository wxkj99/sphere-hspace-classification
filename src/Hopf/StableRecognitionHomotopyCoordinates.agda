{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionHomotopyCoordinates where

-- The Nat-coordinate isomorphism on an actual homotopy module agrees
-- with the homotopy map of the specified pointed path transport.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (Group→AbGroup)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; π-comm)
open import Hopf.StableRecognitionExactCoupleCoordinates
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionPointedFiberSquare as Pointed
import Hopf.StableRecognitionLongRelativeLES as Identity

module-of : (n : ℕ) → Pointed₀ → LeftModule Integral.ℤRing ℓ-zero
module-of n X = Integral.integral (Group→AbGroup (πGr (suc n) X) (π-comm n))

pointed-carry : {X Y : Pointed₀} → X ≡ Y → X →∙ Y
pointed-carry p = ≃∙map (Pointed.pointed-path-equivalence p)

pointed-carry-refl : (X : Pointed₀) → pointed-carry (refl {x = X}) ≡ idfun∙ X
pointed-carry-refl X = cong ≃∙map
  (JRefl (λ Y _ → X ≃∙ Y) (idEquiv (typ X) , refl))

π-carry : (n : ℕ) {X Y : Pointed₀} (p : X ≡ Y) (x : π (suc (suc n)) X)
  → fst (πHom (suc n) (pointed-carry p)) x
    ≡ fst (LinearIso.forward (path-iso (cong (module-of n) p))) x
π-carry n {X} p = J (λ Y p → (x : π (suc (suc n)) X)
    → fst (πHom (suc n) (pointed-carry p)) x
      ≡ fst (LinearIso.forward (path-iso (cong (module-of n) p))) x)
  (λ x → cong (λ f → fst (πHom (suc n) f) x) (pointed-carry-refl X)
    ∙ Identity.π-identity (suc n) X x
    ∙ sym (cong (λ e → fst (LinearIso.forward e) x) (path-iso-refl (module-of n X)))) p
