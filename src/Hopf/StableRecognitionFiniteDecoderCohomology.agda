{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionFiniteDecoderCohomology where

-- Descend the actual pointed decoder-step square to set truncations
-- and the library's specified pi/Omega coordinate.  No new coordinate
-- is chosen and no exponent-two hypothesis is needed for this square.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; GrIso-πΩ-π)
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Height
import Hopf.StableRecognitionFiniteDecoderStep as Finite
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionLoopReassociationNormalization as Standard
import Hopf.StableRecognitionFiberNaturality as Compose
import Hopf.StableRecognitionLongRelativeLES as Identity

module At (A : ℕ → Pointed₀) (step : (q : ℕ) → Ω (A (suc q)) →∙ A q) where
  private
    module D = Finite.At A step

  H : ℕ → Type
  H q = ST.∥ typ (A q) ∥₂

  coefficient : (a q : ℕ) → π (suc a) (A (Height.height (suc a) q)) → H q
  coefficient a q = ST.map (fst (D.decode (suc a) q))

  higher : (a q : ℕ) → π (suc (suc a)) (A (suc (Height.height (suc a) q))) → H q
  higher a q = ST.map (fst (D.raised-decoder (suc a) q))

  raised-filler : (a q : ℕ)
    → PathP (λ i → π (suc (suc a)) (A (Finite.height-suc (suc a) q i)) → H q)
        (coefficient (suc a) q) (higher a q)
  raised-filler a q i = ST.map (fst
    (subst-filler (λ d → (Ω^ (suc (suc a))) (A d) →∙ A q)
      (Finite.height-suc (suc a) q) (D.decode (suc (suc a)) q) i))

  private
    recursive-step : (a q : ℕ)
      (x : π (suc a) (Ω (A (suc (Height.height (suc a) q)))))
      → higher a q
          (Iso.fun (fst (Reassociate.group-coordinate a
            (A (suc (Height.height (suc a) q))))) x)
        ≡ coefficient a q (fst (πHom a (step (Height.height (suc a) q))) x)
    recursive-step a q = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂ (cong (λ h → fst h p) (D.square (suc a) q)))

  step-coordinate : (a q : ℕ)
    (x : π (suc a) (Ω (A (suc (Height.height (suc a) q)))))
    → higher a q
        (Iso.fun (fst (GrIso-πΩ-π {A = A (suc (Height.height (suc a) q))} a)) x)
      ≡ coefficient a q (fst (πHom a (step (Height.height (suc a) q))) x)
  step-coordinate a q x = cong (higher a q)
      (sym (Standard.group-coordinate a (A (suc (Height.height (suc a) q))) x))
    ∙ recursive-step a q x

  raise-coordinate : (a q : ℕ)
    (raise : A (Height.height (suc a) q) →∙ Ω (A (suc (Height.height (suc a) q))))
    (section : step (Height.height (suc a) q) ∘∙ raise
      ≡ id∙ (A (Height.height (suc a) q)))
    (x : π (suc a) (A (Height.height (suc a) q)))
    → higher a q
        (Iso.fun (fst (GrIso-πΩ-π {A = A (suc (Height.height (suc a) q))} a))
          (fst (πHom a raise) x)) ≡ coefficient a q x
  raise-coordinate a q raise section x = step-coordinate a q (fst (πHom a raise) x)
    ∙ cong (coefficient a q)
      (sym (Compose.π-compose a (step (Height.height (suc a) q)) raise x)
        ∙ cong (λ h → fst (πHom a h) x) section
        ∙ Identity.π-identity a (A (Height.height (suc a) q)) x)
