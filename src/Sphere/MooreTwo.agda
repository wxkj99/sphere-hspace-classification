{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreTwo where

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
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; isHom-suspMap)
open import Sphere.Moore using (M₄; M₄∙; deg2; deg2∙)

-- The desuspension is the cofibre of the co-H double on S³.
deg2₃∙ : S₊∙ 3 →∙ S₊∙ 3
deg2₃∙ = ∙Π (idfun∙ (S₊∙ 3)) (idfun∙ (S₊∙ 3))

M′ : Type₀
M′ = cofib (fst deg2₃∙)

M′∙ : Pointed₀
M′∙ = cofib∙ (fst deg2₃∙)

-- The library's suspension map contracts the base meridian; the ordinary
-- suspension is more convenient for the pushout interchange equivalence.
opaque
  suspMap-normalize : {A : Pointed₀} (n : ℕ) (f : S₊∙ (suc n) →∙ A)
    → suspMap n f ≡ suspFun∙ (fst f)
  fst (suspMap-normalize {A = A} n f i) north = north
  fst (suspMap-normalize {A = A} n f i) south = merid (pt A) i
  fst (suspMap-normalize {A = A} n f i) (merid a j) =
    compPath-filler (merid (fst f a)) (sym (merid (pt A))) (~ i) j
  snd (suspMap-normalize n f i) = refl

  suspension-deg2 : suspFun∙ (fst deg2₃∙) ≡ deg2∙
  suspension-deg2 = sym (suspMap-normalize 2 deg2₃∙)
    ∙ isHom-suspMap 2 (idfun∙ (S₊∙ 3)) (idfun∙ (S₊∙ 3))
    ∙ cong₂ (∙Π {n = 4})
        (suspMap-normalize 2 (idfun∙ (S₊∙ 3)) ∙ suspFun∙IdFun)
        (suspMap-normalize 2 (idfun∙ (S₊∙ 3)) ∙ suspFun∙IdFun)

-- Suspension commutes with the cofibre, by the library's 3-by-3 lemma.
-- Everything below is at universe zero, as are the Moore spaces in use.
module SuspensionCofibre {A B : Type₀} (f : A → B) where
  private
    open 3x3-span
    grid : 3x3-span
    grid = record
      { A00 = Unit ; A02 = Unit ; A04 = Unit
      ; A20 = Unit ; A22 = A    ; A24 = B
      ; A40 = Unit ; A42 = Unit ; A44 = Unit
      ; f10 = λ _ → tt ; f12 = λ _ → tt ; f14 = λ _ → tt
      ; f30 = λ _ → tt ; f32 = λ _ → tt ; f34 = λ _ → tt
      ; f01 = λ _ → tt ; f21 = λ _ → tt ; f41 = λ _ → tt
      ; f03 = λ _ → tt ; f23 = f        ; f43 = λ _ → tt
      ; H11 = λ _ → refl ; H13 = λ _ → refl
      ; H31 = λ _ → refl ; H33 = λ _ → refl }

    unitIso : Iso (Pushout (idfun Unit) (idfun Unit)) Unit
    unitIso = PushoutAlongEquiv (idEquiv Unit) (idfun Unit)

    suspUnitIso : Iso (PushoutSusp Unit) Unit
    suspUnitIso = compIso PushoutSuspIsoSusp (invIso UnitIsoSuspUnit)

    right-square : (x : PushoutSusp A)
      → PushoutSusp→Susp (f□3 grid x) ≡ suspFun f (PushoutSusp→Susp x)
    right-square (inl _) = refl
    right-square (inr _) = refl
    right-square (push a j) i =
      (cong-∙∙ PushoutSusp→Susp refl (push (f a)) refl
       ∙ sym (rUnit (merid (f a)))) i j

    left : Iso (A□○ grid) (cofib (suspFun f))
    left = pushoutIso _ _ _ _
      PushoutSusp≃Susp (isoToEquiv suspUnitIso) PushoutSusp≃Susp
      refl (funExt right-square)

    right : Iso (A○□ grid) (Susp (cofib f))
    right = compIso
      (pushoutIso _ _ _ _ (idEquiv (cofib f))
        (isoToEquiv unitIso) (isoToEquiv unitIso) refl refl)
      PushoutSuspIsoSusp

  suspension-cofibre : Iso (cofib (suspFun f)) (Susp (cofib f))
  suspension-cofibre = compIso (invIso left)
    (compIso (3x3-Iso grid) right)

  suspension-cofibre∙ : cofib∙ (suspFun f) ≃∙ Susp∙ (cofib f)
  suspension-cofibre∙ = isoToEquiv suspension-cofibre , refl

-- This specific equivalence fixes the co-H structure once and for all.
-- Do not replace twoM₄ by an arbitrary extension or by a pointwise sum.
opaque
  M₄-suspension : M₄∙ ≃∙ Susp∙ M′
  M₄-suspension = subst (λ h → cofib∙ (fst h) ≃∙ Susp∙ M′)
    suspension-deg2 (SuspensionCofibre.suspension-cofibre∙ (fst deg2₃∙))

fromSuspM′ : Susp∙ M′ →∙ M₄∙
fromSuspM′ = ≃∙map (invEquiv∙ M₄-suspension)

toSuspM′ : M₄∙ →∙ Susp∙ M′
toSuspM′ = ≃∙map M₄-suspension

-- Co-H double, transported along M₄ ≃ Susp M′.
twoM₄ : M₄∙ →∙ M₄∙
twoM₄ = ·Susp M′∙ fromSuspM′ fromSuspM′ ∘∙ toSuspM′
