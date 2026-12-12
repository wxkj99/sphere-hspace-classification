{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}

module Obstruction.TwoTorsionReduction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (equivToIso; invEq; retEq)
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.Isomorphism using (Iso; isoFunInjective)
open import Cubical.Foundations.Pointed
  using (_→∙_; _≃∙_; idfun∙; const∙; _∘∙_; ≃∙map; invEquiv∙; compEquiv∙)
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡)
open import Cubical.HITs.S2.Base using (S²∙)
open import Cubical.HITs.SmashProduct.Base
  using (_⋀_; _⋀∙_; _⋀→∙_; ⋀^→Homogeneous≡)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
  using (GroupHom; GroupEquiv; IsGroupHom)
open import Cubical.Homotopy.Connected
  using (isConnectedFunSubtr; isEquiv→isConnected)
open import Cubical.Homotopy.Group.Base using (π'Gr; π'∘∙Hom)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; isConnectedSuspMap)

open import Quaternion.Instance using (one)
open import Obstruction.TripleHopf
  using (X; homX; alpha; h∙; factor; FactorNull; factor-null→TotalAssoc)
open import Obstruction.SphereRepresentative
  using (e₂; e₃; e₉; pointedSmashEquiv; pointedSphereSmash)
open import Annihilator.LowSphereExponent
  using (TwoTorsion; concreteTwoTorsion; isEquivSetTruncMap; transferTwoTorsion)
open import Annihilator.HomotopyConnectivity using (connectedFun→π'Equiv)
open import Reduction.Associativity using (TotalAssoc)

-- analysis/18-two-torsion-reduction.md, §1: peel off one Hopf factor.
H′ : ((X ⋀∙ X) ⋀ S²∙) → ((S²∙ ⋀∙ S²∙) ⋀ S²∙)
H′ = fst ((h∙ ⋀→∙ h∙) ⋀→∙ idfun∙ S²∙)

idh : ((X ⋀∙ X) ⋀ X) → ((X ⋀∙ X) ⋀ S²∙)
idh = fst (idfun∙ (X ⋀∙ X) ⋀→∙ h∙)

opaque
  factor≡peeled : factor ≡ (λ t → alpha (H′ (idh t)))
  factor≡peeled =
    ⋀^→Homogeneous≡ 2 (λ _ → X)
      {f = factor} {g = λ t → alpha (H′ (idh t))} homX
      λ { ((x , y) , z) → refl }

-- §2: use the same left-associated sphere coordinates as e₉.
opaque
  e₈ : ((X ⋀∙ X) ⋀∙ S²∙) ≃∙ S₊∙ 8
  e₈ = compEquiv∙
    (pointedSmashEquiv
      (compEquiv∙ (pointedSmashEquiv e₃ e₃) (pointedSphereSmash 3 3)) e₂)
    (pointedSphereSmash 6 2)

F∙ : S₊∙ 9 →∙ X
F∙ = (factor , refl) ∘∙ ≃∙map (invEquiv∙ e₉)

β∙ : S₊∙ 8 →∙ X
β∙ = (alpha ∘ H′ , refl) ∘∙ ≃∙map (invEquiv∙ e₈)

γ∙ : S₊∙ 9 →∙ S₊∙ 8
γ∙ = ≃∙map e₈ ∘∙ ((idh , refl) ∘∙ ≃∙map (invEquiv∙ e₉))

opaque
  F∙≡β∘γ : F∙ ≡ β∙ ∘∙ γ∙
  F∙≡β∘γ = →∙Homogeneous≡ homX (funExt λ s →
    funExt⁻ factor≡peeled (invEq (fst e₉) s)
      ∙ cong (alpha ∘ H′)
          (sym (retEq (fst e₈) (idh (invEq (fst e₉) s)))))

-- §3: the stock suspension maps, weakened from indices 3,4,5,6 to 2.
-- Literal numerals make all the index arithmetic judgmental.
opaque
  suspensionπ₅S⁴≃π₆S⁵ :
    GroupEquiv (π'Gr 4 (S₊∙ 4)) (π'Gr 5 (S₊∙ 5))
  suspensionπ₅S⁴≃π₆S⁵ =
    (suspMapπ'Hom {A = S₊∙ 4} 4 .fst ,
      isEquivSetTruncMap
        {A = S₊∙ 5 →∙ S₊∙ 4} {B = S₊∙ 6 →∙ S₊∙ 5}
        (suspMap {A = S₊∙ 4} 4)
        (isConnectedFunSubtr 2 1 (suspMap {A = S₊∙ 4} 4)
          (isConnectedSuspMap 4 3)))
    , suspMapπ'Hom {A = S₊∙ 4} 4 .snd

  suspensionπ₆S⁵≃π₇S⁶ :
    GroupEquiv (π'Gr 5 (S₊∙ 5)) (π'Gr 6 (S₊∙ 6))
  suspensionπ₆S⁵≃π₇S⁶ =
    (suspMapπ'Hom {A = S₊∙ 5} 5 .fst ,
      isEquivSetTruncMap
        {A = S₊∙ 6 →∙ S₊∙ 5} {B = S₊∙ 7 →∙ S₊∙ 6}
        (suspMap {A = S₊∙ 5} 5)
        (isConnectedFunSubtr 2 2 (suspMap {A = S₊∙ 5} 5)
          (isConnectedSuspMap 5 4)))
    , suspMapπ'Hom {A = S₊∙ 5} 5 .snd

  suspensionπ₇S⁶≃π₈S⁷ :
    GroupEquiv (π'Gr 6 (S₊∙ 6)) (π'Gr 7 (S₊∙ 7))
  suspensionπ₇S⁶≃π₈S⁷ =
    (suspMapπ'Hom {A = S₊∙ 6} 6 .fst ,
      isEquivSetTruncMap
        {A = S₊∙ 7 →∙ S₊∙ 6} {B = S₊∙ 8 →∙ S₊∙ 7}
        (suspMap {A = S₊∙ 6} 6)
        (isConnectedFunSubtr 2 3 (suspMap {A = S₊∙ 6} 6)
          (isConnectedSuspMap 6 5)))
    , suspMapπ'Hom {A = S₊∙ 6} 6 .snd

  suspensionπ₈S⁷≃π₉S⁸ :
    GroupEquiv (π'Gr 7 (S₊∙ 7)) (π'Gr 8 (S₊∙ 8))
  suspensionπ₈S⁷≃π₉S⁸ =
    (suspMapπ'Hom {A = S₊∙ 7} 7 .fst ,
      isEquivSetTruncMap
        {A = S₊∙ 8 →∙ S₊∙ 7} {B = S₊∙ 9 →∙ S₊∙ 8}
        (suspMap {A = S₊∙ 7} 7)
        (isConnectedFunSubtr 2 4 (suspMap {A = S₊∙ 7} 7)
          (isConnectedSuspMap 7 6)))
    , suspMapπ'Hom {A = S₊∙ 7} 7 .snd

opaque
  twoTorsionπ₉S⁸ : TwoTorsion (π'Gr 8 (S₊∙ 8))
  twoTorsionπ₉S⁸ =
    transferTwoTorsion (π'Gr 7 (S₊∙ 7)) (π'Gr 8 (S₊∙ 8))
      suspensionπ₈S⁷≃π₉S⁸
      (transferTwoTorsion (π'Gr 6 (S₊∙ 6)) (π'Gr 7 (S₊∙ 7))
        suspensionπ₇S⁶≃π₈S⁷
        (transferTwoTorsion (π'Gr 5 (S₊∙ 5)) (π'Gr 6 (S₊∙ 6))
          suspensionπ₆S⁵≃π₇S⁶
          (transferTwoTorsion (π'Gr 4 (S₊∙ 4)) (π'Gr 5 (S₊∙ 5))
            suspensionπ₅S⁴≃π₆S⁵ concreteTwoTorsion)))

-- §4: only the actual obstruction class is asserted to have square one.
c : π'Gr 8 X .fst
c = ST.∣ F∙ ∣₂

opaque
  obstructionTwoTorsion :
    GroupStr._·_ (π'Gr 8 X .snd) c c ≡ GroupStr.1g (π'Gr 8 X .snd)
  obstructionTwoTorsion =
    cong₂ (GroupStr._·_ (π'Gr 8 X .snd)) q q
      ∙ sym (IsGroupHom.pres· (Φ .snd) d d)
      ∙ cong (Φ .fst) (twoTorsionπ₉S⁸ d)
      ∙ IsGroupHom.pres1 (Φ .snd)
    where
    Φ : GroupHom (π'Gr 8 (S₊∙ 8)) (π'Gr 8 X)
    Φ = π'∘∙Hom 8 β∙

    d : π'Gr 8 (S₊∙ 8) .fst
    d = ST.∣ γ∙ ∣₂

    q : c ≡ Φ .fst d
    q = cong ST.∣_∣₂ F∙≡β∘γ

-- §5: reflection along an injective homomorphism, hence an equivalence.
NoTwoTorsion : ∀ {ℓ} → Group ℓ → Type ℓ
NoTwoTorsion G = (a : G .fst) →
  GroupStr._·_ (G .snd) a a ≡ GroupStr.1g (G .snd)
  → a ≡ GroupStr.1g (G .snd)

opaque
  reflectNoTwoTorsion-injective : ∀ {ℓ ℓ'} (G : Group ℓ) (H : Group ℓ')
    (f : GroupHom G H)
    → ((x y : G .fst) → f .fst x ≡ f .fst y → x ≡ y)
    → NoTwoTorsion H → NoTwoTorsion G
  reflectNoTwoTorsion-injective G H f injective HH a aa =
    injective a (GroupStr.1g (G .snd))
      (HH (f .fst a)
        (sym (IsGroupHom.pres· (f .snd) a a)
          ∙ cong (f .fst) aa
          ∙ IsGroupHom.pres1 (f .snd))
        ∙ sym (IsGroupHom.pres1 (f .snd)))

opaque
  reflectNoTwoTorsion : ∀ {ℓ ℓ'} (G : Group ℓ) (H : Group ℓ')
    → GroupEquiv G H → NoTwoTorsion H → NoTwoTorsion G
  reflectNoTwoTorsion G H e =
    reflectNoTwoTorsion-injective G H (e .fst .fst , e .snd)
      (isoFunInjective (equivToIso (e .fst)))

opaque
  π₉X≃π₉S³ : GroupEquiv (π'Gr 8 X) (π'Gr 8 (S₊∙ 3))
  π₉X≃π₉S³ = connectedFun→π'Equiv 8 (≃∙map e₃)
    (isEquiv→isConnected (e₃ .fst .fst) (e₃ .fst .snd) 11)

opaque
  -- A representative equality supplies a genuine factor nullhomotopy.
  -- It will only be used under propositional truncation below.
  F∙≡const→FactorNull : F∙ ≡ const∙ (S₊∙ 9) X → FactorNull
  F∙≡const→FactorNull p t =
    cong factor (sym (retEq (fst e₉) t))
      ∙ cong (λ f → f .fst (e₉ .fst .fst t)) p

opaque
  -- Conditional and propositionally truncated: the sphere hypothesis is
  -- not established in this module.
  assocS³-from-π₉ : NoTwoTorsion (π'Gr 8 (S₊∙ 3)) → PT.∥ TotalAssoc ∥₁
  assocS³-from-π₉ HH =
    PT.map factor-null→TotalAssoc
      (PT.map F∙≡const→FactorNull
        (Iso.fun (ST.PathIdTrunc₀Iso {a = F∙} {b = const∙ (S₊∙ 9) X})
          (reflectNoTwoTorsion (π'Gr 8 X) (π'Gr 8 (S₊∙ 3))
            π₉X≃π₉S³ HH c obstructionTwoTorsion)))
