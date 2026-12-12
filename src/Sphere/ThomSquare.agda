{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.ThomSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Transport
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.HITs.Pushout using (Pushout; inl; inr; push; pushoutIso')
open import Cubical.Homotopy.Group.Base using (π'Gr)
import Cubical.Homotopy.HopfInvariant.Base as HI
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (Ring; Ring→AbGroup)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
open import Cubical.Cohomology.EilenbergMacLane.Gysin
  using (module GysinCon; module genThom)
open import Quaternion.Instance using (S³')
open import Quaternion.Sphere using (S³'≃S³)
open import Annihilator.QuaternionicHopf using (HopfFam; totalS⁷)
import Sphere.LInput as L
open import Sphere.Moore using (pointed-class-equal)
open import Sphere.K2Cohomology
  using (connected-positive; exact-zero-isEquiv; cancel-subst-isEquiv;
         constants-isEquiv)

open Iso
open PlusBis

B : Type
B = Susp S³'

B∙ : Pointed ℓ-zero
B∙ = B , north

P : B → Type
P = HopfFam

T : Type
T = Σ B P

fibreSphere : Iso S³' (S₊ 3)
fibreSphere = compIso (equivToIso S³'≃S³) IsoS³S3

baseSphere : Iso B (S₊ 4)
baseSphere = congSuspIso fibreSphere

opaque
  base-connected : isConnected 3 B
  base-connected = isConnectedRetractFromIso 3 baseSphere
    (isConnectedSubtr 3 2 (sphereConnected 4))

  total-connected : isConnected 8 T
  total-connected = isConnectedRetractFromIso 8 totalS⁷ (sphereConnected 7)

-- These pointed maps do not depend on the coefficient ring.
module SphereMaps where
  ν-map : S₊∙ 7 →∙ S₊∙ 4
  fst ν-map x = fun baseSphere (fst (inv totalS⁷ x))
  snd ν-map = refl

  ν₄ : fst (π'Gr 6 (S₊∙ 4))
  ν₄ = ST.∣ ν-map ∣₂

  -- Exact interface used by Sphere.Endgame, including its pointing.
  sphere₃ : L.X ≃∙ S₊∙ 3
  sphere₃ = isoToEquiv (compIso (equivToIso S³'≃S³) IsoS³S3) , refl

  sphere₄ : L.B ≃∙ S₊∙ 4
  sphere₄ = congSuspEquiv (fst sphere₃) , refl

  total₇ : L.T ≃∙ S₊∙ 7
  total₇ = isoToEquiv totalS⁷ , refl

  ν₄∙ : S₊∙ 7 →∙ S₊∙ 4
  ν₄∙ = ≃∙map sphere₄ ∘∙ (L.pr ∘∙ ≃∙map (invEquiv∙ total₇))

  opaque
    ν₄-class : ν₄ ≡ ST.∣ ν₄∙ ∣₂
    ν₄-class = pointed-class-equal (sphereConnected 4) ν-map ν₄∙ refl

open SphereMaps public

-- Prove the Thom calculation before specializing the coefficient ring.
module WithCoefficients (CR : CommRing ℓ-zero) where
  open SphereMaps public

  module G = GysinCon B∙ P base-connected CR 3 (isoToEquiv fibreSphere)
  module O = genThom B∙ (λ b → Susp∙ (P b)) base-connected CR 4
    (G.Q≃ 3 G.eq)
  module Th = G.con 3 G.eq O.c O.c-id

  Z = CommRing→AbGroup CR
  R = CommRing→Ring CR

  e : coHom 4 Z B
  e = G.e O.c-id

  opaque
    H³-total-zero : (x : coHom 3 Z T) → x ≡ 0ₕ 3
    H³-total-zero = connected-positive Z 2 (north , inv fibreSphere north)
      (isConnectedSubtr 5 3 total-connected)

    H⁴-total-zero : (x : coHom 4 Z T) → x ≡ 0ₕ 4
    H⁴-total-zero = connected-positive Z 3 (north , inv fibreSphere north)
      (isConnectedSubtr 6 2 total-connected)

  private
    four≤four : 4 ≤ 4
    four≤four = suc-≤-suc (suc-≤-suc (suc-≤-suc (suc-≤-suc zero-≤)))

  opaque
    e-Gysin-isEquiv : isEquiv (G.⌣-hom O.c-id 4 four≤four .fst)
    e-Gysin-isEquiv = exact-zero-isEquiv
      (G.mapₗ O.c-id 3 four≤four)
      (G.⌣-hom O.c-id 4 four≤four)
      (G.mapᵣ O.c-id 4)
      H³-total-zero H⁴-total-zero
      (G.Ker-⌣⊂Im-mapₗ O.c-id 3 four≤four)
      (G.Ker-mapᵣ⊂Im--⌣ O.c-id 4 four≤four)

    cup-e-isEquiv : isEquiv (λ (x : coHom 0 Z B) → _⌣_ {G'' = R} {n = 0} {m = 4} x e)
    cup-e-isEquiv = cancel-subst-isEquiv (λ n → coHom n Z B)
      (G.minusPath O.c-id 4 four≤four)
      (λ (x : coHom 0 Z B) → _⌣_ {G'' = R} {n = 0} {m = 4} x e)
      e-Gysin-isEquiv

  -- The generator statement without choosing a basis for H⁴(B).
  constants : AbGroupEquiv Z (coHomGr 0 Z B)
  fst constants = (λ z → ST.∣ (λ _ → z) ∣₂)
    , constants-isEquiv Z north (isConnectedSubtr 2 1 base-connected)
  snd constants = makeIsGroupHom (λ _ _ → refl)

  cup-e : AbGroupEquiv (coHomGr 0 Z B) (coHomGr 4 Z B)
  fst cup-e = (λ x → _⌣_ {G'' = R} {n = 0} {m = 4} x e) , cup-e-isEquiv
  snd cup-e = makeIsGroupHom (λ x y → distrR⌣ {G'' = R} 0 4 x y e)

  e-generator : AbGroupEquiv Z (coHomGr 4 Z B)
  e-generator = compGroupEquiv constants cup-e

  opaque
    e-generator-one : e-generator .fst .fst (1ₖ {G'' = R}) ≡ e
    e-generator-one = cong ST.∣_∣₂
      (funExt λ b → 1ₖ-⌣ₖ {G'' = R} 4 (O.c b .fst south))

  -- The actual cofibre of fst : T → B, not an extension over a projective plane.
  C : Type
  C = G.EP

  C∙ : Pointed ℓ-zero
  C∙ = G.EP∙

  Thom⁰ : AbGroupEquiv (coHomGr 0 Z B) (coHomRedGr 4 Z C∙)
  Thom⁰ = Th.ϕGrEquiv 0

  Thom⁴ : AbGroupEquiv (coHomGr 4 Z B) (coHomRedGr 8 Z C∙)
  Thom⁴ = Th.ϕGrEquiv 4

  -- The meridian slide is the checked ring-generic lemma.
  import Sphere.SuspCup as SC

  private
    realize : (k : ℕ) → ((b : B) → Susp∙ (P b) →∙ EM∙ Z k)
      → G.FP∙ →∙ EM∙ Z k
    realize k = inv (G.mapIso (isHomogeneousEM k))

    c-square : (b : B) → Susp∙ (P b) →∙ EM∙ Z 8
    fst (c-square b) x = _⌣ₖ_ {G'' = R} {n = 4} {m = 4}
      (O.c b .fst south) (O.c b .fst x)
    snd (c-square b) = cong
      (_⌣ₖ_ {G'' = R} {n = 4} {m = 4} (O.c b .fst south)) (O.c b .snd)
      ∙ ⌣ₖ-0ₖ {G'' = R} 4 4 (O.c b .fst south)

    tFP : G.FP∙ →∙ EM∙ Z 4
    tFP = realize 4 O.c

    ttFP : G.FP∙ →∙ EM∙ Z 8
    fst ttFP x = _⌣ₖ_ {G'' = R} {n = 4} {m = 4} (fst tFP x) (fst tFP x)
    snd ttFP = cong₂ (_⌣ₖ_ {G'' = R} {n = 4} {m = 4}) (snd tFP) (snd tFP)
      ∙ 0ₖ-⌣ₖ {G'' = R} 4 4 (0ₖ 4)

  opaque
    Thom-square-raw : ttFP ≡ realize 8 c-square
    Thom-square-raw = isoFunInjective (G.mapIso (isHomogeneousEM {G = Z} 8))
      ttFP (realize 8 c-square)
      (funExt λ b → →∙Homogeneous≡ (isHomogeneousEM 8)
        (funExt λ x → SC.SuspCupSquare-left R 4 (O.c b .fst) (O.c b .snd) x))

  t : coHom 4 Z C
  t = ST.∣ (λ x → fst tFP (G.EP→FP x)) ∣₂

  Thom-unreduced : (i : ℕ)
    → AbGroupEquiv (coHomGr i Z B) (coHomGr (i +' 4) Z C)
  Thom-unreduced zero = compGroupEquiv (Th.ϕGrEquiv 0)
    (invGroupEquiv (coHom≅coHomRed 3 Z C∙))
  Thom-unreduced (suc i) = compGroupEquiv (Th.ϕGrEquiv (suc i))
    (invGroupEquiv (coHom≅coHomRed (suc (i + 3)) Z C∙))

  opaque
    Thom-square : _⌣_ {G'' = R} {n = 4} {m = 4} t t
      ≡ Thom-unreduced 4 .fst .fst e
    Thom-square = cong ST.∣_∣₂ (funExt λ x →
      cong (λ f → fst f (G.EP→FP x)) Thom-square-raw)

    Thom-unit : Thom-unreduced 0 .fst .fst (1ₕ {G'' = R}) ≡ t
    Thom-unit = cong ST.∣_∣₂ (funExt λ x →
      cong (λ f → fst f (G.EP→FP x))
        (cong (realize 4) (funExt λ b → →∙Homogeneous≡ (isHomogeneousEM 4)
          (funExt λ q → 1ₖ-⌣ₖ {G'' = R} 4 (O.c b .fst q)))))

  t-generator : AbGroupEquiv Z (coHomGr 4 Z C)
  t-generator = compGroupEquiv constants (Thom-unreduced 0)

  t-square-generator : AbGroupEquiv Z (coHomGr 8 Z C)
  t-square-generator = compGroupEquiv e-generator (Thom-unreduced 4)

  opaque
    t-generator-one : t-generator .fst .fst (1ₖ {G'' = R}) ≡ t
    t-generator-one = Thom-unit

    t-square-generator-one : t-square-generator .fst .fst (1ₖ {G'' = R})
      ≡ _⌣_ {G'' = R} {n = 4} {m = 4} t t
    t-square-generator-one = cong (Thom-unreduced 4 .fst .fst) e-generator-one
      ∙ sym Thom-square

  -- The forward map goes from the library's cofibre to the bundle's
  -- cofibre, and restricts on the base to the inverse sphere equivalence.
  cofibreSphere : Iso (HI.HopfInvariantPush 2 (fst ν-map)) C
  cofibreSphere = pushoutIso'
    (λ _ → tt) (fst ν-map) (λ _ → tt) (fst {B = P})
    (isoToEquiv (invIso totalS⁷)) (idEquiv _) (isoToEquiv (invIso baseSphere))
    refl (funExt λ x → ret baseSphere (fst (inv totalS⁷ x)))
