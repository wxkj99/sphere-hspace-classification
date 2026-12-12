{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}

module Obstruction.SphereRepresentative where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (compIso; isoToEquiv)
open import Cubical.Foundations.Pointed
  using (Pointed; _→∙_; _≃∙_; ≃∙map; invEquiv∙; compEquiv∙; _∘∙_)
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Sigma.Base using (_×_)
open import Cubical.HITs.S2.Base using (S²∙)
open import Cubical.HITs.Susp.Base using (S²≃SuspS¹; north)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀≃)
open import Cubical.HITs.Sn.Base using (S₊; S₊∙)
open import Cubical.HITs.Sn.Multiplication using (SphereSmashIso; IsoSphereJoin)

open import Quaternion.Instance using (one)
open import Quaternion.Sphere using (joinIso; ΩK2IsoS¹)
open import Obstruction.TripleHopf
  using (X; alpha; alpha∙; H³; factor; FactorNull; factor-null→TotalAssoc)
open import Reduction.Associativity using (TotalAssoc)

-- analysis/13-sphere-representatives.md: change of presentations only.
-- The association is the one used by the actual TripleHopf maps.
tripleSmash : ∀ {ℓ} → Pointed ℓ → Pointed ℓ
tripleSmash A = (A ⋀∙ A) ⋀∙ A

D₆∙ D₉∙ : Pointed ℓ-zero
D₆∙ = tripleSmash S²∙
D₉∙ = tripleSmash X

-- Pointed carrier equivalences.
e₂ : S²∙ ≃∙ S₊∙ 2
e₂ = S²≃SuspS¹ , refl

e₃ : X ≃∙ S₊∙ 3
e₃ = isoToEquiv
  (compIso (joinIso ΩK2IsoS¹ ΩK2IsoS¹) (IsoSphereJoin 1 1)) , refl

-- The smash basepoint is inl tt, independently of the basepoint paths.
pointedSmashEquiv : ∀ {ℓ ℓ'} {A B : Pointed ℓ} {C D : Pointed ℓ'}
  → A ≃∙ B → C ≃∙ D → (A ⋀∙ C) ≃∙ (B ⋀∙ D)
pointedSmashEquiv e f = ⋀≃ e f , refl

pointedSphereSmash : (n m : ℕ) → (S₊∙ n ⋀∙ S₊∙ m) ≃∙ S₊∙ (n + m)
pointedSphereSmash n m = isoToEquiv (SphereSmashIso n m) , refl

-- Keep the large stock inverse constructions out of later conversion checks.
opaque
  e₆ : D₆∙ ≃∙ S₊∙ 6
  e₆ = compEquiv∙
    (pointedSmashEquiv
      (compEquiv∙ (pointedSmashEquiv e₂ e₂) (pointedSphereSmash 2 2)) e₂)
    (pointedSphereSmash 4 2)

  e₉ : D₉∙ ≃∙ S₊∙ 9
  e₉ = compEquiv∙
    (pointedSmashEquiv
      (compEquiv∙ (pointedSmashEquiv e₃ e₃) (pointedSphereSmash 3 3)) e₃)
    (pointedSphereSmash 6 3)

-- Closed pointed representatives, conjugating the actual constructed maps.
H³∙ : D₉∙ →∙ D₆∙
H³∙ = H³ , refl

factor∙ : D₉∙ →∙ X
factor∙ = factor , refl

alpha₆∙ : S₊∙ 6 →∙ S₊∙ 3
alpha₆∙ = ≃∙map e₃ ∘∙ (alpha∙ ∘∙ ≃∙map (invEquiv∙ e₆))

HopfCube₉₆∙ : S₊∙ 9 →∙ S₊∙ 6
HopfCube₉₆∙ = ≃∙map e₆ ∘∙ (H³∙ ∘∙ ≃∙map (invEquiv∙ e₉))

representative₉∙ : S₊∙ 9 →∙ S₊∙ 3
representative₉∙ = ≃∙map e₃ ∘∙ (factor∙ ∘∙ ≃∙map (invEquiv∙ e₉))

alpha₆ : S₊ 6 → S₊ 3
alpha₆ = fst alpha₆∙

HopfCube₉₆ : S₊ 9 → S₊ 6
HopfCube₉₆ = fst HopfCube₉₆∙

representative₉ : S₊ 9 → S₊ 3
representative₉ = fst representative₉∙

-- This compares the conjugated actual maps, not external η or ν conventions.
alpha₆-HopfCube₉₆ : (s : S₊ 9)
  → alpha₆ (HopfCube₉₆ s) ≡ representative₉ s
alpha₆-HopfCube₉₆ s =
  cong (fst (fst e₃) ∘ alpha)
    (retEq (fst e₆) (H³ (invEq (fst e₉) s)))

-- Untruncated nullhomotopy types and explicit implications only.
Representative₉Null : Type
Representative₉Null = (s : S₊ 9) → representative₉ s ≡ north

representative₉-null→FactorNull : Representative₉Null → FactorNull
representative₉-null→FactorNull null t =
  sym (retEq (fst e₃) (factor t))
  ∙ cong (invEq (fst e₃)) image-null
  ∙ retEq (fst e₃) one
  where
  image-null : fst (fst e₃) (factor t) ≡ north
  image-null =
    sym (cong (fst (fst e₃) ∘ factor) (retEq (fst e₉) t))
    ∙ null (fst (fst e₉) t)

FactorNull→representative₉-null : FactorNull → Representative₉Null
FactorNull→representative₉-null null s =
  cong (fst (fst e₃)) (null (invEq (fst e₉) s))

-- No equivalence or round-trip equality of nullhomotopy witnesses is asserted.
representative₉-null↔FactorNull :
  (Representative₉Null → FactorNull) × (FactorNull → Representative₉Null)
representative₉-null↔FactorNull =
  representative₉-null→FactorNull , FactorNull→representative₉-null

representative₉-null→TotalAssoc : Representative₉Null → TotalAssoc
representative₉-null→TotalAssoc =
  factor-null→TotalAssoc ∘ representative₉-null→FactorNull

-- No nullity inhabitant, class-zero assertion, or group-order computation.
