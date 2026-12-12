{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
-- The stock Pi4S3 summary explicitly uses this sound unification strategy
-- to avoid expensive comparisons of its transported group structures.

module Annihilator.LowSphereExponent where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
  using (isEquiv; equivToIso; invEq; secEq)
open import Cubical.Foundations.Pointed using (_→∙_)
open import Cubical.Foundations.Isomorphism
  using (Iso; compIso; invIso; isoToEquiv; isoFunInjective)
open import Cubical.HITs.Sn.Base using (S₊∙)
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Truncation.Properties using (setTruncTrunc2Iso)
open import Cubical.Data.Bool.Base using (false; true)
open import Cubical.Algebra.Group.Base using (Group; GroupStr)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/2≅Bool)
open import Cubical.Algebra.Group.Morphisms using (GroupEquiv; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (compGroupEquiv; GroupIso→GroupEquiv)
open import Cubical.Homotopy.Connected
  using (isConnectedFun; connectedTruncIso)
open import Cubical.Homotopy.Group.Base using (π'Gr)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; suspMapπ'Hom; isConnectedSuspMap)
import Cubical.Homotopy.Group.Pi4S3.DirectProof as DirectProof

-- §2 only. This is a property of the group of truncated classes, not
-- a choice of nullhomotopies for untruncated representatives.
TwoTorsion : ∀ {ℓ} → Group ℓ → Type ℓ
TwoTorsion G = (a : G .fst) →
  GroupStr._·_ (G .snd) a a ≡ GroupStr.1g (G .snd)

twoTorsionBool : TwoTorsion BoolGroup
twoTorsionBool false = refl
twoTorsionBool true = refl

opaque
  -- Reflect the exponent bound by injectivity, without group-path transport.
  reflectTwoTorsion : ∀ {ℓ} (G H : Group ℓ)
    → GroupEquiv G H → TwoTorsion H → TwoTorsion G
  reflectTwoTorsion G H e HH x =
    isoFunInjective (equivToIso (e .fst))
      (GroupStr._·_ (G .snd) x x) (GroupStr.1g (G .snd))
      (IsGroupHom.pres· (e .snd) x x
        ∙ HH (e .fst .fst x)
        ∙ sym (IsGroupHom.pres1 (e .snd)))

opaque
  -- Seal the direct equivalence, using its exact sphere-map source type.
  π₄S³≃Bool : GroupEquiv (π'Gr 3 (S₊∙ 3)) BoolGroup
  π₄S³≃Bool =
    compGroupEquiv DirectProof.BrunerieGroupEquiv
      (GroupIso→GroupEquiv ℤGroup/2≅Bool)

opaque
  twoTorsionπ₄S³ : TwoTorsion (π'Gr 3 (S₊∙ 3))
  twoTorsionπ₄S³ =
    reflectTwoTorsion (π'Gr 3 (S₊∙ 3)) BoolGroup
      π₄S³≃Bool twoTorsionBool

opaque
  -- A 2-connected map induces an equivalence on set truncations.
  -- Compare the truncation-Iso composite with the actual ST.map f,
  -- rather than replacing that map by an abstract equivalence.
  isEquivSetTruncMap : ∀ {ℓ} {A B : Type ℓ}
    (f : A → B) (conn : isConnectedFun 2 f)
    → isEquiv (ST.map f)
  isEquivSetTruncMap {ℓ} {A} {B} f conn =
    subst {A = ST.∥ A ∥₂ → ST.∥ B ∥₂}
      {x = Iso.fun comparisonIso} {y = ST.map f}
      (λ g → isEquiv g)
      (funExt comparison) (isoToEquiv comparisonIso .snd)
    where
    comparisonIso : Iso ST.∥ A ∥₂ ST.∥ B ∥₂
    comparisonIso =
      compIso (setTruncTrunc2Iso {A = A})
        (compIso (connectedTruncIso {A = A} {B = B} 2 f conn)
          (invIso (setTruncTrunc2Iso {A = B})))

    comparison : (x : ST.∥ A ∥₂) →
      Iso.fun comparisonIso x ≡ ST.map f x
    comparison =
      ST.elim {A = A}
        {B = λ x → Iso.fun comparisonIso x ≡ ST.map f x}
        (λ x → isProp→isSet
          (ST.squash₂ (Iso.fun comparisonIso x) (ST.map f x)))
        (λ a → refl)

opaque
  -- (2 + 3) ∸ 3 = 2: representatives S⁴ →∙ S³ suspend to S⁵ →∙ S⁴.
  is2ConnectedSuspMapS³ :
    isConnectedFun 2 (suspMap {A = S₊∙ 3} 3)
  is2ConnectedSuspMapS³ = isConnectedSuspMap 3 2

opaque
  isEquivSuspMapπ₄S³ :
    isEquiv (suspMapπ'Hom {A = S₊∙ 3} 3 .fst)
  isEquivSuspMapπ₄S³ =
    isEquivSetTruncMap
      {A = S₊∙ 4 →∙ S₊∙ 3} {B = S₊∙ 5 →∙ S₊∙ 4}
      (suspMap {A = S₊∙ 3} 3) is2ConnectedSuspMapS³

-- The underlying function is exactly the stock suspension homomorphism.
-- Its equivalence proof is opaque, while its homomorphism laws are stock.
suspensionπ₄S³≃π₅S⁴ :
  GroupEquiv (π'Gr 3 (S₊∙ 3)) (π'Gr 4 (S₊∙ 4))
suspensionπ₄S³≃π₅S⁴ =
  ((suspMapπ'Hom {A = S₊∙ 3} 3 .fst) , isEquivSuspMapπ₄S³)
  , (suspMapπ'Hom {A = S₊∙ 3} 3 .snd)

opaque
  -- Push the bound forward using an inverse image and homomorphism laws.
  transferTwoTorsion : ∀ {ℓ} (G H : Group ℓ)
    → GroupEquiv G H → TwoTorsion G → TwoTorsion H
  transferTwoTorsion G H e HG y =
    sym (cong₂ (GroupStr._·_ (H .snd)) q q)
      ∙ sym (IsGroupHom.pres· (e .snd) x x)
      ∙ cong (e .fst .fst) (HG x)
      ∙ IsGroupHom.pres1 (e .snd)
    where
    x : G .fst
    x = invEq (e .fst) y

    q : e .fst .fst x ≡ y
    q = secEq (e .fst) y

opaque
  -- π'Gr n is π_{n+1}: this proves π₅(S⁴), not π₆(S³).
  concreteTwoTorsion : TwoTorsion (π'Gr 4 (S₊∙ 4))
  concreteTwoTorsion =
    transferTwoTorsion (π'Gr 3 (S₊∙ 3)) (π'Gr 4 (S₊∙ 4))
      suspensionπ₄S³≃π₅S⁴ twoTorsionπ₄S³
