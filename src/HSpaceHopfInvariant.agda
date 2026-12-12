{-# OPTIONS --cubical --safe --guardedness --lossy-unification #-}
module HSpaceHopfInvariant where

-- The actual H-space multiplication gives a sphere bundle whose total space
-- is the join of two spheres.  Its Thom class and square are integral
-- generators.  All cup products below use the SAME old integer-cohomology
-- model as Cubical.Homotopy.HopfInvariant.Base.
open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit using (tt)
open import Cubical.Data.Int using (pos; abs)
open import Cubical.HITs.Pushout using (inl; inr; pushoutIso')
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.HSpace using (HSpace)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
import Cubical.ZCohomology.Base as ZC
import Cubical.ZCohomology.Properties as ZP
import Cubical.ZCohomology.GroupStructure as ZA
import Cubical.ZCohomology.Gysin as ZG
open import Cubical.ZCohomology.Groups.Sn using (H⁰-Sⁿ≅ℤ)
import Cubical.ZCohomology.RingStructure.CupProduct as ZCup
import Cubical.ZCohomology.RingStructure.RingLaws as ZL
import Cubical.Homotopy.HopfInvariant.Base as HI
open import Hopf.Invariant using (AttachingMap; H)
open import HSpaceHopfAlgebra
import HSpaceHopfFibration as Fibration

open Iso
open PlusBis

module At (k : ℕ) (h : HSpace (S₊∙ (suc k))) where
  open Fibration.At k h using (B; B∙; P; T; totalSphere; attaching-map)
  d : ℕ
  d = 2 + k
  top-degree : ℕ
  top-degree = d +' d

  private
    paths : (x y : B) → ST.∥ x ≡ y ∥₂
    paths x y = inv TR.setTruncTrunc2Iso
      (isConnectedPath 2
        (isConnectedSubtr' k 3 (sphereConnected (2 + k))) x y .fst)

  module Old = ZG.Gysin B∙ P paths d idIso refl
  module Pre = ZG.preThom B∙ P

  C : Type
  C = Pre.Ẽ

  cofibreSphere : Iso (HI.HopfInvariantPush k (fst attaching-map)) C
  cofibreSphere = pushoutIso'
    (λ _ → tt) (fst attaching-map) (λ _ → tt) (fst {B = P})
    (isoToEquiv (invIso totalSphere)) (idEquiv _) (idEquiv _)
    refl refl

  private
    _⊙ₖ_ : ZC.coHomK d → ZC.coHomK d → ZC.coHomK top-degree
    _⊙ₖ_ = ZCup._⌣ₖ_ {n = d} {m = d}
    _⊙_ : ZC.coHom d C → ZC.coHom d C → ZC.coHom top-degree C
    _⊙_ = ZCup._⌣_ {n = d} {m = d}

    tFP : (Pre.F̃ , inl tt) →∙ ZC.coHomK-ptd d
    tFP = Pre.Q→F̃ Old.c

    ttFP : (Pre.F̃ , inl tt) →∙ ZC.coHomK-ptd top-degree
    fst ttFP x = fst tFP x ⊙ₖ fst tFP x
    snd ttFP = ZL.⌣ₖ-0ₖ d d (ZC.coHom-pt d)

    c-square : (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd top-degree
    fst (c-square b) q = Old.c b .fst south ⊙ₖ Old.c b .fst q
    snd (c-square b) = cong (Old.c b .fst south ⊙ₖ_) (Old.c b .snd)
      ∙ ZL.⌣ₖ-0ₖ d d (Old.c b .fst south)

  opaque
    square-raw : ttFP ≡ Pre.Q→F̃ c-square
    square-raw = isoFunInjective (Pre.IsoF̃Q {A = ZC.coHomK-ptd top-degree})
      ttFP (Pre.Q→F̃ c-square)
      (funExt λ b → →∙Homogeneous≡ (ZP.isHomogeneousKn top-degree)
        (funExt λ { north → old-square d (Old.c b .fst) (Old.c b .snd) north
                  ; south → old-square d (Old.c b .fst) (Old.c b .snd) south
                  ; (merid f i) → old-square d (Old.c b .fst) (Old.c b .snd) (merid f i)}))

  t : ZC.coHom d C
  t = ST.∣ (λ x → fst tFP (Pre.invFE x)) ∣₂

  Thom⁰ : GroupEquiv (ZA.coHomGr 0 B) (ZA.coHomGr d C)
  Thom⁰ = compGroupEquiv (Old.ϕ 0)
    (ZP.coHomGr≅coHomRedGr (suc k) (C , inl tt))

  Thomᵈ : GroupEquiv (ZA.coHomGr d B) (ZA.coHomGr top-degree C)
  Thomᵈ = compGroupEquiv (Old.ϕ d)
    (ZP.coHomGr≅coHomRedGr (2 + (k + suc k)) (C , inl tt))

  constants : GroupEquiv ℤGroup (ZA.coHomGr 0 B)
  constants = GroupIso→GroupEquiv (invGroupIso (H⁰-Sⁿ≅ℤ (suc k)))

  t-generator : GroupEquiv ℤGroup (ZA.coHomGr d C)
  t-generator = compGroupEquiv constants Thom⁰

  opaque
    Thom-square : t ⊙ t ≡ Thomᵈ .fst .fst Old.e
    Thom-square = cong ST.∣_∣₂ (funExt λ x →
      cong (λ f → fst f (Pre.invFE x)) square-raw)

  opaque
    t-generator-one : t-generator .fst .fst (pos 1) ≡ t
    t-generator-one = congS
      (λ (c : (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd d) →
        ST.∣ (λ (x : C) → fst (Pre.Q→F̃ c) (Pre.invFE x)) ∣₂)
      (funExt λ b → →∙Homogeneous≡
        {f∙ = ZG.g B∙ Pre.Q Old.0-connB d idIso refl Old.c Old.c-ptd b 0 (pos 1)}
        {g∙ = Old.c b} (ZP.isHomogeneousKn d)
        (funExt λ q → ZL.lUnit⌣ₖ d (Old.c b .fst q)))

  restriction : GroupEquiv (ZA.coHomGr d C) (ZA.coHomGr d B)
  restriction = compGroupEquiv (pull d cofibreSphere)
    (GroupIso→GroupEquiv (HI.HIPSphereCohomIso k attaching-map ,
      ZA.coHomMorph d inr .snd))

  Cf : Type
  Cf = HI.HopfInvariantPush k (fst attaching-map)

  τ : ZC.coHom d Cf
  τ = pull d cofibreSphere .fst .fst t

  γd : GroupEquiv ℤGroup (ZA.coHomGr d Cf)
  γd = compGroupEquiv t-generator (pull d cofibreSphere)

  γtop : GroupEquiv ℤGroup (ZA.coHomGr top-degree Cf)
  γtop = compGroupEquiv t-generator
    (compGroupEquiv restriction (compGroupEquiv Thomᵈ (pull top-degree cofibreSphere)))

  opaque
    γd-one : γd .fst .fst (pos 1) ≡ τ
    γd-one = cong (pull d cofibreSphere .fst .fst) t-generator-one

    γtop-one : γtop .fst .fst (pos 1) ≡ ZCup._⌣_ {n = d} {m = d} τ τ
    γtop-one = cong (λ x → pull top-degree cofibreSphere .fst .fst
        (Thomᵈ .fst .fst (restriction .fst .fst x))) t-generator-one
      ∙ cong (pull top-degree cofibreSphere .fst .fst) (sym Thom-square)
      ∙ pull-cup d d cofibreSphere t t

    unit : abs (H k attaching-map) ≡ 1
    unit = original-unit-from-square k attaching-map τ γd γtop γd-one γtop-one

-- A closed, map-level bridge for EVERY positive sphere dimension.
-- This theorem does not assume parity or an associativity structure.
hspace-Hopf-map : (k : ℕ) (h : HSpace (S₊∙ (suc k)))
  → Σ[ f ∈ AttachingMap k ] abs (H k f) ≡ 1
hspace-Hopf-map k h = Fibration.At.attaching-map k h , At.unit k h
