{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqSuspension where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
open import Cubical.Homotopy.Group.Base using (∙Π)
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isHom-suspMap)
open import Sphere.MooreTwo
  using (M′; M′∙; M₄-suspension; suspMap-normalize; module SuspensionCofibre)
open import Sphere.MooreSqCofibre using (K; K∙)

sphere-double : (n : ℕ) → S₊∙ (suc n) →∙ S₊∙ (suc n)
sphere-double n = ∙Π (idfun∙ (S₊∙ (suc n))) (idfun∙ (S₊∙ (suc n)))

P : Type₀
P = cofib (fst (sphere-double 0))

P∙ : Pointed₀
P∙ = cofib∙ (fst (sphere-double 0))

opaque
  -- No degree-classification choice is needed: these particular degree-two
  -- maps are co-H doubles, and the suspension homomorphism preserves them.
  sphere-double-suspension : (n : ℕ)
    → suspFun∙ (fst (sphere-double n)) ≡ sphere-double (suc n)
  sphere-double-suspension n = sym (suspMap-normalize n (sphere-double n))
    ∙ isHom-suspMap n (idfun∙ (S₊∙ (suc n))) (idfun∙ (S₊∙ (suc n)))
    ∙ cong₂ (∙Π {n = suc (suc n)})
        (suspMap-normalize n (idfun∙ (S₊∙ (suc n))) ∙ suspFun∙IdFun)
        (suspMap-normalize n (idfun∙ (S₊∙ (suc n))) ∙ suspFun∙IdFun)

  double-cofibre-suspension : (n : ℕ)
    → cofib∙ (fst (sphere-double (suc n)))
      ≃∙ Susp∙ (cofib (fst (sphere-double n)))
  double-cofibre-suspension n = subst
    (λ f → cofib∙ (fst f) ≃∙ Susp∙ (cofib (fst (sphere-double n))))
    (sphere-double-suspension n)
    (SuspensionCofibre.suspension-cofibre∙ (fst (sphere-double n)))

  -- The desuspension M′ appearing in the definition of twoM₄ is Σ²P.
  M′-double-suspension : M′∙ ≃∙ Susp∙ (Susp P)
  M′-double-suspension = compEquiv∙ (double-cofibre-suspension 1)
    (congSuspEquiv (fst (double-cofibre-suspension 0)) , refl)

-- Pointed cofibre congruence, including the chosen cofibre basepoint.
cofibre-map-path : {A B : Type₀} {f g : A → B}
  → f ≡ g → cofib∙ f ≃∙ cofib∙ g
cofibre-map-path {A = A} {B = B} {f = f} p =
  isoToEquiv (pushoutIso (λ _ → tt) f (λ _ → tt) _
    (idEquiv A) (idEquiv Unit) (idEquiv B) refl p) , refl

suspension-double : (A : Pointed₀) → Susp∙ (typ A) →∙ Susp∙ (typ A)
suspension-double A = ·Susp A (idfun∙ (Susp∙ (typ A))) (idfun∙ (Susp∙ (typ A)))

opaque
  -- Removing the conjugating equivalence does not change the cofibre.
  -- Equivalence induction supplies all basepoint coherence at once.
  transported-double-cofibre : (A : Pointed₀) {X : Pointed₀}
    (e : X ≃∙ Susp∙ (typ A))
    → cofib∙ (fst (·Susp A (≃∙map (invEquiv∙ e)) (≃∙map (invEquiv∙ e))
                         ∘∙ ≃∙map e))
      ≃∙ cofib∙ (fst (suspension-double A))
  transported-double-cofibre A = Equiv∙J
    (λ X e → cofib∙ (fst (·Susp A (≃∙map (invEquiv∙ e)) (≃∙map (invEquiv∙ e))
                              ∘∙ ≃∙map e))
               ≃∙ cofib∙ (fst (suspension-double A)))
    (cofibre-map-path (cong fst (cong₂ (·Susp A) inverse-id inverse-id)))
    where
    inverse-id : ≃∙map (invEquiv∙ (idEquiv (Susp (typ A)) , refl))
               ≡ idfun∙ (Susp∙ (typ A))
    inverse-id = ΣPathP (refl , sym (rUnit refl))

  K-suspension-double : K∙ ≃∙ cofib∙ (fst (suspension-double M′∙))
  K-suspension-double = transported-double-cofibre M′∙ M₄-suspension
