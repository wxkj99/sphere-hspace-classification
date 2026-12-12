{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.K2Cohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn
open import Cubical.HITs.S1 using (isGroupoidS¹)
import Cubical.HITs.Truncation as TR
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.CommRing
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Gysin using (module GysinCon; module genThom)
open import Cubical.HITs.Susp using (Susp∙)
import Cubical.ZCohomology.Base as Z
import Cubical.ZCohomology.Properties as ZP

open PlusBis
open Iso

K₂ : Type₀
K₂ = Z.coHomK 2

k₂ : K₂
k₂ = Z.coHom-pt 2

ι : S₊ 2 → K₂
ι = TR.∣_∣ₕ

P : K₂ → Type₀
P b = k₂ ≡ b

opaque
  K₂-connected : isConnected 3 K₂
  K₂-connected = ZP.isConnectedKn 1

  path-fibre-circle : P k₂ ≃ S₊ 1
  path-fibre-circle = compEquiv (invEquiv (ZP.Kn≃ΩKn+1 {n = 1}))
    (isoToEquiv (TR.truncIdempotentIso 3 isGroupoidS¹))

  total-contractible : isContr (Σ K₂ P)
  total-contractible = isContrSingl k₂

-- Generic lemmas isolate the set-truncation and exactness bookkeeping.
private
  variable
    ℓ ℓA ℓB ℓC ℓD : Level

opaque
  positive-constant : {A : Type ℓA} (G : AbGroup ℓ) (n : ℕ)
    (a : EM G (suc n))
    → ST.∣ (λ (_ : A) → a) ∣₂ ≡ 0ₕ (suc n)
  positive-constant G n = EM→Prop G n (λ _ → ST.squash₂ _ _) refl

  positive-contractible : {A : Type ℓA} (G : AbGroup ℓ)
    → isContr A → (n : ℕ) (x : coHom (suc n) G A) → x ≡ 0ₕ (suc n)
  positive-contractible G (a , contraction) n =
    ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      cong ST.∣_∣₂ (funExt (λ b → cong f (sym (contraction b))))
      ∙ positive-constant G n (f a)

  connected-positive : {A : Type ℓA} (G : AbGroup ℓ) (n : ℕ)
    (a : A) → isConnected (suc (suc (suc n))) A
    → (x : coHom (suc n) G A) → x ≡ 0ₕ (suc n)
  connected-positive G n a connected =
    ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      cong ST.∣_∣₂ (funExt (λ b → cong (TR.rec (hLevelEM G (suc n)) f)
        (isContr→isProp connected TR.∣ b ∣ₕ TR.∣ a ∣ₕ)))
      ∙ positive-constant G n (f a)

  exact-zero-isEquiv :
    {L : Group ℓA} {A : Group ℓB} {B : Group ℓC} {D : Group ℓD}
    (l : GroupHom L A) (f : GroupHom A B) (r : GroupHom B D)
    → ((x : fst L) → x ≡ GroupStr.1g (snd L))
    → ((x : fst D) → x ≡ GroupStr.1g (snd D))
    → ((x : fst A) → isInKer f x → isInIm l x)
    → ((x : fst B) → isInKer r x → isInIm f x)
    → isEquiv (fst f)
  exact-zero-isEquiv {A = A} l f r zeroL zeroD ker-f ker-r =
    BijectionIsoToGroupEquiv (bijIso f injective surjective) .fst .snd
    where
    injective : isInjective f
    injective x p = PT.rec (GroupStr.is-set (snd A) _ _)
      (λ { (y , q) → sym q ∙ cong (fst l) (zeroL y)
                               ∙ IsGroupHom.pres1 (snd l) })
      (ker-f x p)

    surjective : isSurjective f
    surjective y = ker-r y (zeroD (fst r y))

opaque
  cancel-subst-isEquiv : {A : Type ℓA} (B : ℕ → Type ℓB)
    {n m : ℕ} (p : n ≡ m) (f : A → B n)
    → isEquiv (subst B p ∘ f) → isEquiv f
  cancel-subst-isEquiv B p f ef =
    subst isEquiv (funExt (λ x → subst⁻Subst B p (f x)))
      (compEquiv ((subst B p ∘ f) , ef) (substEquiv B (sym p)) .snd)

  equiv-zero : {A : AbGroup ℓA} {B : AbGroup ℓB}
    (e : AbGroupEquiv A B)
    → ((x : fst A) → x ≡ AbGroupStr.0g (snd A))
    → (y : fst B) → y ≡ AbGroupStr.0g (snd B)
  equiv-zero e zeroA y = sym (secEq (fst e) y)
    ∙ cong (e .fst .fst) (zeroA (invEq (fst e) y))
    ∙ IsGroupHom.pres1 (snd e)

  constants-isEquiv : {A : Type ℓA} (G : AbGroup ℓ) (a : A)
    → isConnected 2 A
    → isEquiv (λ (g : fst G) → ST.∣ (λ (_ : A) → g) ∣₂)
  constants-isEquiv {A = A} G a connected = isoToIsEquiv constantIso
    where
    setG : isSet (fst G)
    setG = AbGroupStr.is-set (snd G)
    constantIso : Iso (fst G) (coHom 0 G A)
    fun constantIso g = ST.∣ (λ _ → g) ∣₂
    inv constantIso = ST.rec setG (λ f → f a)
    sec constantIso = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      λ f → cong ST.∣_∣₂ (funExt λ b →
        cong (TR.rec setG f)
          (isContr→isProp connected TR.∣ a ∣ₕ TR.∣ b ∣ₕ))
    ret constantIso g = refl

module _ (R : CommRing ℓ) where
  private
    G = CommRing→AbGroup R

  module K2Gysin = GysinCon (K₂ , k₂) P K₂-connected R 1 path-fibre-circle
  private
    module Orientation = genThom (K₂ , k₂) (λ b → Susp∙ (P b))
      K₂-connected R 2 (K2Gysin.Q≃ 1 K2Gysin.eq)
    -- Gysin's anonymous inner module repeats its c-id parameter.
    orientation-id = Orientation.c-id

  -- The Euler class of the oriented circle path fibration, with the
  -- orientation chosen by GysinCon from the sphere generator.
  eK₂ : coHom 2 G K₂
  eK₂ = K2Gysin.e orientation-id

  opaque
    K2-H¹-zero : (x : coHom 1 G K₂) → x ≡ 0ₕ 1
    K2-H¹-zero = connected-positive G 0 k₂ K₂-connected

    K2-total-zero : (n : ℕ) (x : coHom (suc n) G (Σ K₂ P))
      → x ≡ 0ₕ (suc n)
    K2-total-zero = positive-contractible G total-contractible

  private
    two≤ : (i : ℕ) → 2 ≤ suc (suc i)
    two≤ i = suc-≤-suc (suc-≤-suc zero-≤)

  opaque
    K2-Gysin-isEquiv : (i : ℕ)
      → isEquiv (K2Gysin.⌣-hom orientation-id (suc (suc i)) (two≤ i) .fst)
    K2-Gysin-isEquiv i = exact-zero-isEquiv
      (K2Gysin.mapₗ orientation-id (suc i) (two≤ i))
      (K2Gysin.⌣-hom orientation-id (suc (suc i)) (two≤ i))
      (K2Gysin.mapᵣ orientation-id (suc (suc i)))
      (K2-total-zero i) (K2-total-zero (suc i))
      (K2Gysin.Ker-⌣⊂Im-mapₗ orientation-id (suc i) (two≤ i))
      (K2Gysin.Ker-mapᵣ⊂Im--⌣ orientation-id (suc (suc i)) (two≤ i))

  -- The library cup product lands in i +' 2.  First remove the Gysin
  -- degree transport, then transport by +'≡+ to the requested i + 2.
  cup-e : (i : ℕ) → coHom i G K₂ → coHom (i +' 2) G K₂
  cup-e i x = _⌣_ {G'' = CommRing→Ring R} x eK₂

  opaque
    cup-e-isEquiv : (i : ℕ) → isEquiv (cup-e i)
    cup-e-isEquiv i = cancel-subst-isEquiv (λ j → coHom j G K₂)
      (K2Gysin.minusPath orientation-id (suc (suc i)) (two≤ i))
      (cup-e i) (K2-Gysin-isEquiv i)

  cup-e-equiv : (i : ℕ)
    → AbGroupEquiv (coHomGr i G K₂) (coHomGr (i +' 2) G K₂)
  fst (cup-e-equiv i) = cup-e i , cup-e-isEquiv i
  snd (cup-e-equiv i) = makeIsGroupHom
    (λ x y → distrR⌣ {G'' = CommRing→Ring R} i 2 x y eK₂)

  -- Underlying map: x ↦ subst (λ j → coHom j G K₂) (+'≡+ i 2) (x ⌣ eK₂).
  K2-⌣e : (i : ℕ)
    → AbGroupEquiv (coHomGr i G K₂) (coHomGr (i + 2) G K₂)
  K2-⌣e i = compGroupEquiv (cup-e-equiv i) (substℕ-coHom (+'≡+ i 2))

  opaque
    K2-odd : (k : ℕ) (x : coHom (suc (2 · k)) G K₂)
      → x ≡ 0ₕ (suc (2 · k))
    K2-odd zero = K2-H¹-zero
    K2-odd (suc k) = equiv-zero
      (compGroupEquiv (K2-⌣e (suc (2 · k)))
        (substℕ-coHom (+-comm (suc (2 · k)) 2 ∙ sym (cong suc (·-suc 2 k)))))
      (K2-odd k)

  -- univTrunc has forward map precomposition with ∣_∣ₕ; setTruncIso
  -- therefore has exactly the cohomological restriction as forward map.
  K2-res : coHom 2 G K₂ ≃ coHom 2 G (S₊ 2)
  K2-res = isoToEquiv (ST.setTruncIso
    (TR.univTrunc 4 {B = EM G 2 , hLevelEM G 2}))

  K2-res-equiv : AbGroupEquiv (coHomGr 2 G K₂) (coHomGr 2 G (S₊ 2))
  fst K2-res-equiv = K2-res
  snd K2-res-equiv = coHomHom 2 ι .snd

  K2-constants : AbGroupEquiv G (coHomGr 0 G K₂)
  fst K2-constants = (λ g → ST.∣ (λ _ → g) ∣₂)
    , constants-isEquiv G k₂ (isConnectedSubtr 2 1 K₂-connected)
  snd K2-constants = makeIsGroupHom (λ _ _ → refl)

  -- No choice of a numerical/sign normalization on H²(S²; R) is needed:
  -- scalar multiplication by the restricted Euler class is an isomorphism.
  e-res-gen : AbGroupEquiv G (coHomGr 2 G (S₊ 2))
  e-res-gen = compGroupEquiv K2-constants
    (compGroupEquiv (K2-⌣e 0) K2-res-equiv)
