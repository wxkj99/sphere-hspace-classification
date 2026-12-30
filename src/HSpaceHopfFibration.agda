{-# OPTIONS --cubical --safe --guardedness #-}
module HSpaceHopfFibration where

open import Topology hiding (inl; inr)
open import Cubical.Foundations.Pointed
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Data.Sigma using (Σ-cong-iso-fst; Σ-cong-equiv-snd; Σ-swap-≃; lUnit*×Iso)
open import Cubical.HITs.Join using (joinPushout-iso-join)
open import Cubical.HITs.Pushout using (pushoutIso')
open import Cubical.HITs.Pushout.Flattening using (module FlatteningLemma)
open import Cubical.HITs.Susp using (Susp≃PushoutSusp*)
open import Cubical.HITs.Sn
open import Cubical.HITs.Sn.Multiplication using (IsoSphereJoin)
open import Cubical.Homotopy.HSpace using (HSpace)

module At (k : ℕ) (h : HSpace (S₊∙ (suc k))) where
  open HSpace h
  private
    X = S₊ (suc k)
    translate : (f : X → X → X) → (∀ x → f (ptSn (suc k)) x ≡ x) → ∀ a → isEquiv (f a)
    translate f unit = sphereElim k (λ a → isProp→isOfHLevelSuc k (isPropIsEquiv (f a)))
      (subst isEquiv (sym (funExt unit)) (idIsEquiv X))

    right left : X → X ≃ X
    right a = (λ z → μ z a) , translate (λ y x → μ x y) μᵣ a
    left a = μ a , translate μ μₗ a
    pole : X → Unit* {ℓ-zero}
    pole _ = tt*
    module F = FlatteningLemma pole pole (λ _ → X) (λ _ → X) right
    base = equivToIso (Susp≃PushoutSusp* {ℓ-zero} {ℓ-zero} {ℓ-zero} {X})

  B∙ = S₊∙ (2 + k)
  B = S₊ (2 + k)
  P : B → Type
  P x = F.E (Iso.fun base x)
  T = Σ B P

  -- In the flattened total space, (a,x) ↦ (x,μ x a) turns the two
  -- legs into projections, hence the total space is the join X * X.
  totalSphere : Iso T (S₊ (suc (suc k + suc k)))
  totalSphere = compIso (Σ-cong-iso-fst {B = F.E} base)
    (compIso F.FlattenIso.isom
      (compIso (pushoutIso' F.Σf F.Σg fst snd coordinates end end refl refl)
        (compIso (joinPushout-iso-join X X) (IsoSphereJoin (suc k) (suc k)))))
    where
    coordinates : X × X ≃ X × X
    coordinates = compEquiv Σ-swap-≃ (Σ-cong-equiv-snd left)
    end : Unit* {ℓ-zero} × X ≃ X
    end = isoToEquiv lUnit*×Iso
