{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Geometry.TotalPathJoin where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; compEquiv; isEquiv)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv; invIso)
open import Cubical.Foundations.GroupoidLaws using (cong-∙∙)
open import Cubical.Foundations.Transport using (substInPathsL)
open import Cubical.Data.Sigma using (_×_; Σ-assoc-Iso; Σ-contractFst)
open import Cubical.Data.Unit using (tt; isContr→≃Unit)
open import Cubical.HITs.Join.Base as Join using (join)
open import Cubical.HITs.Pushout.Base as PO
  using (Pushout; PushoutSusp; PushoutSusp→Susp; PushoutSusp≃Susp)
open import Cubical.HITs.Pushout.Properties using (pushoutEquiv)
open import Cubical.HITs.Susp.Base using (Susp; north; south; merid)
open import Cubical.HITs.Susp.Properties using (congSuspIso)
open import Cubical.HITs.Sn.Base using (S₊)
open import Cubical.ZCohomology.GroupStructure using (0ₖ)

open import Quaternion.Instance using (K2; Q)
open import Quaternion.Sphere using (ΩK2IsoS¹)

-- §3 of analysis/07-partial-uniform-coordinates.md only.
-- Total joins are pushouts of the total projections.
module TotalJoinPushout {ℓ ℓA ℓC : Level}
  (D : Type ℓ) (A : D → Type ℓA) (C : D → Type ℓC) where

  Apex : Type (ℓ-max ℓ (ℓ-max ℓA ℓC))
  Apex = Σ[ d ∈ D ] (A d × C d)

  leftProjection : Apex → Σ D A
  leftProjection (d , x , y) = d , x

  rightProjection : Apex → Σ D C
  rightProjection (d , x , y) = d , y

  totalJoinIsoPushout : Iso (Σ[ d ∈ D ] join (A d) (C d))
                            (Pushout leftProjection rightProjection)
  Iso.fun totalJoinIsoPushout (d , Join.inl x) = PO.inl (d , x)
  Iso.fun totalJoinIsoPushout (d , Join.inr y) = PO.inr (d , y)
  Iso.fun totalJoinIsoPushout (d , Join.push x y i) = PO.push (d , x , y) i
  Iso.inv totalJoinIsoPushout (PO.inl (d , x)) = d , Join.inl x
  Iso.inv totalJoinIsoPushout (PO.inr (d , y)) = d , Join.inr y
  Iso.inv totalJoinIsoPushout (PO.push (d , x , y) i) = d , Join.push x y i
  Iso.sec totalJoinIsoPushout (PO.inl (d , x)) = refl
  Iso.sec totalJoinIsoPushout (PO.inr (d , y)) = refl
  Iso.sec totalJoinIsoPushout (PO.push (d , x , y) i) = refl
  Iso.ret totalJoinIsoPushout (d , Join.inl x) = refl
  Iso.ret totalJoinIsoPushout (d , Join.inr y) = refl
  Iso.ret totalJoinIsoPushout (d , Join.push x y i) = refl

-- Contract the singleton base of the reassociated apex, and both
-- singleton endpoints. The comparison squares to constant Unit maps
-- are definitionally reflexive; stock pushout equivalence does the rest.
totalPathJoin≃Susp : ∀ {ℓ} (D : Type ℓ) (a c : D)
  → (Σ[ d ∈ D ] join (a ≡ d) (c ≡ d)) ≃ Susp (c ≡ a)
totalPathJoin≃Susp D a c =
  compEquiv (isoToEquiv totalJoinIsoPushout)
    (compEquiv totalPushout≃PushoutSusp PushoutSusp≃Susp)
  where
  open TotalJoinPushout D (λ d → a ≡ d) (λ d → c ≡ d)

  apex≃Path : Apex ≃ (c ≡ a)
  apex≃Path = compEquiv (isoToEquiv (invIso Σ-assoc-Iso))
    (Σ-contractFst {B = λ z → c ≡ fst z} (isContrSingl a))

  totalPushout≃PushoutSusp : Pushout leftProjection rightProjection
                          ≃ PushoutSusp (c ≡ a)
  totalPushout≃PushoutSusp =
    pushoutEquiv leftProjection rightProjection (λ _ → tt) (λ _ → tt)
      apex≃Path (isContr→≃Unit (isContrSingl a))
                (isContr→≃Unit (isContrSingl c)) refl refl

-- At the base point conjK (0ₖ 2) is definitionally 0ₖ 2.
-- This identification uses no multiplication or coordinate change.
E₀ : Type
E₀ = Σ[ h ∈ K2 ] Q (0ₖ 2) h

E₀≃S² : E₀ ≃ S₊ 2
E₀≃S² = compEquiv (totalPathJoin≃Susp K2 (0ₖ 2) (0ₖ 2))
                   (isoToEquiv (congSuspIso ΩK2IsoS¹))

-- §6: an explicit forward representative, with no choice of an external
-- Hopf-map orientation. The only path simplifications are stock lemmas.
totalHopf : ∀ {ℓ} (D : Type ℓ) (a c : D)
  → (Σ[ d ∈ D ] join (a ≡ d) (c ≡ d)) → Susp (c ≡ a)
totalHopf D a c (d , Join.inl p) = north
totalHopf D a c (d , Join.inr p′) = south
totalHopf D a c (d , Join.push p p′ i) = merid (p′ ∙ sym p) i

totalPathJoin≃Susp-fun : ∀ {ℓ} (D : Type ℓ) (a c : D)
  (x : Σ[ d ∈ D ] join (a ≡ d) (c ≡ d))
  → fst (totalPathJoin≃Susp D a c) x ≡ totalHopf D a c x
totalPathJoin≃Susp-fun D a c (d , Join.inl p) = refl
totalPathJoin≃Susp-fun D a c (d , Join.inr p′) = refl
totalPathJoin≃Susp-fun D a c (d , Join.push p p′ i) j =
  (cong-∙∙ PushoutSusp→Susp refl (PO.push apex) refl
   ∙ sym (doubleCompPath-filler refl (merid apex) refl)
   ∙ cong merid (substInPathsL (sym p) p′)) j i
  where
  apex : c ≡ a
  apex = subst (λ d → c ≡ d) (sym p) p′

totalPathJoin≃Susp-fun≡totalHopf : ∀ {ℓ} (D : Type ℓ) (a c : D)
  → fst (totalPathJoin≃Susp D a c) ≡ totalHopf D a c
totalPathJoin≃Susp-fun≡totalHopf D a c =
  funExt (totalPathJoin≃Susp-fun D a c)

totalHopf-isEquiv : ∀ {ℓ} (D : Type ℓ) (a c : D)
  → isEquiv (totalHopf D a c)
totalHopf-isEquiv D a c =
  subst isEquiv (totalPathJoin≃Susp-fun≡totalHopf D a c)
    (snd (totalPathJoin≃Susp D a c))

-- Restriction along the actual fiber inclusion x ↦ (d , x).
fiberHopf : ∀ {ℓ} (D : Type ℓ) (a c d : D)
  → join (a ≡ d) (c ≡ d) → Susp (c ≡ a)
fiberHopf D a c d x = totalHopf D a c (d , x)

fiberHopf-push : ∀ {ℓ} (D : Type ℓ) (a c d : D)
  (p : a ≡ d) (p′ : c ≡ d)
  → cong (fiberHopf D a c d) (Join.push p p′) ≡ merid (p′ ∙ sym p)
fiberHopf-push D a c d p p′ = refl

totalPathJoin-fiber : ∀ {ℓ} (D : Type ℓ) (a c d : D)
  (x : join (a ≡ d) (c ≡ d))
  → fst (totalPathJoin≃Susp D a c) (d , x) ≡ fiberHopf D a c d x
totalPathJoin-fiber D a c d x = totalPathJoin≃Susp-fun D a c (d , x)
