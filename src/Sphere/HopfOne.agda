{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.HopfOne where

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
open import Cubical.Algebra.CommRing.Instances.Int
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

open import Sphere.SuspCup public
  using (SuspCupVanish; SuspCupSquare; SuspCupSquare-left)
open import Sphere.SuspCup using (pairing-square; turn; turn²)

import Sphere.ThomSquare as TS
open TS public
  using (B; B∙; P; T; fibreSphere; baseSphere; base-connected; total-connected)
open TS.WithCoefficients ℤCommRing public

-- HopfInvariant uses the older integer-cohomology model.  Its Thom
-- theorem is the same theorem, with that model's cup product.  Repeating
-- the calculation there avoids assuming an unproved multiplicative
-- comparison between the two Eilenberg--MacLane implementations.
module LibraryNormalization where
  import Cubical.ZCohomology.Base as ZC
  import Cubical.ZCohomology.Properties as ZP
  import Cubical.ZCohomology.GroupStructure as ZA
  import Cubical.ZCohomology.Gysin as ZG
  import Cubical.ZCohomology.RingStructure.CupProduct as ZCup
  import Cubical.ZCohomology.RingStructure.RingLaws as ZL
  import Cubical.HITs.Truncation as TR
  open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
  open import Cubical.Algebra.Group.Base using (Group; module GroupStr)
  open import Cubical.Data.Int using (ℤ; pos; abs; isSetℤ; ⊎→abs)
  import Cubical.Data.Sum as Sum
  open import Cubical.Algebra.Group.ZAction using (groupEquivPresGen)

  private
    paths : (x y : B) → ST.∥ x ≡ y ∥₂
    paths x y = inv TR.setTruncTrunc2Iso
      (isConnectedPath 2 base-connected x y .fst)

  module Old = ZG.Gysin B∙ P paths 4 baseSphere refl
  module Pre = ZG.preThom B∙ P

  private
    _⊙ₖ_ : ZC.coHomK 4 → ZC.coHomK 4 → ZC.coHomK 8
    _⊙ₖ_ = ZCup._⌣ₖ_ {n = 4} {m = 4}

    _⊙_ : ZC.coHom 4 C → ZC.coHom 4 C → ZC.coHom 8 C
    _⊙_ = ZCup._⌣_ {n = 4} {m = 4}

  opaque
    old-vanish : ∀ {ℓ} {F : Type ℓ} (n m : ℕ)
      (a : Susp F → ZC.coHomK n) (d : Susp F → ZC.coHomK m)
      → a north ≡ ZC.coHom-pt n → d south ≡ ZC.coHom-pt m
      → (x : Susp F) → ZCup._⌣ₖ_ {n = n} {m = m} (a x) (d x) ≡ ZC.coHom-pt (n +' m)
    old-vanish {F = F} n m a d aN dS = h
      where
      cup : ZC.coHomK n → ZC.coHomK m → ZC.coHomK (n +' m)
      cup = ZCup._⌣ₖ_ {n = n} {m = m}
      L : (y : ZC.coHomK m) → cup (a north) y ≡ ZC.coHom-pt (n +' m)
      L y = cong (λ x → cup x y) aN ∙ ZL.0ₖ-⌣ₖ n m y
      Q : (x : ZC.coHomK n) → cup x (d south) ≡ ZC.coHom-pt (n +' m)
      Q x = cong (cup x) dS ∙ ZL.⌣ₖ-0ₖ n m x
      h : (x : Susp F) → cup (a x) (d x) ≡ ZC.coHom-pt (n +' m)
      h north = L (d north)
      h south = Q (a south) ∙ sym (Q (a north)) ∙ L (d south)
      h (merid f i) j = pairing-square cup (cong a (merid f))
        (cong d (merid f)) (ZC.coHom-pt (n +' m)) L Q i j

  opaque
    old-restore : (n : ℕ) (x y : ZC.coHomK n)
      → ZA._+ₖ_ {n = n} (ZA._-ₖ_ {n = n} x y) y ≡ x
    old-restore n x y = sym (ZA.assocₖ n x (ZA.-ₖ_ {n = n} y) y)
      ∙ cong (ZA._+ₖ_ {n = n} x) (ZA.lCancelₖ n y)
      ∙ ZA.rUnitₖ n x

    old-distribute : (n m : ℕ) (x y : ZC.coHomK n) (z : ZC.coHomK m)
      → ZCup._⌣ₖ_ {n = n} {m = m} (ZA._+ₖ_ {n = n} x y) z
        ≡ ZA._+ₖ_ {n = n +' m} (ZCup._⌣ₖ_ {n = n} {m = m} x z)
          (ZCup._⌣ₖ_ {n = n} {m = m} y z)
    old-distribute = ZL.rightDistr-⌣ₖ

    old-left-unit : (n : ℕ) (x : ZC.coHomK n)
      → ZA._+ₖ_ {n = n} (ZC.coHom-pt n) x ≡ x
    old-left-unit = ZA.lUnitₖ

  opaque
    old-square : ∀ {ℓ} {F : Type ℓ} (n : ℕ) (c : Susp F → ZC.coHomK n)
      → c north ≡ ZC.coHom-pt n
      → (x : Susp F) → ZCup._⌣ₖ_ {n = n} {m = n} (c x) (c x)
        ≡ ZCup._⌣ₖ_ {n = n} {m = n} (c south) (c x)
    old-square {F = F} n c cN x =
      cong (λ y → ZCup._⌣ₖ_ {n = n} {m = n} y (c x))
        (sym (old-restore n (c x) (c south)))
      ∙ old-distribute n n (ZA._-ₖ_ {n = n} (c x) (c south)) (c south) (c x)
      ∙ cong (λ y → ZA._+ₖ_ {n = n +' n} y (cup (c south) (c x))) vanishes
      ∙ old-left-unit (n +' n) (cup (c south) (c x))
      where
      cup : ZC.coHomK n → ZC.coHomK n → ZC.coHomK (n +' n)
      cup = ZCup._⌣ₖ_ {n = n} {m = n}
      vanishes : cup (ZA._-ₖ_ {n = n} (c x) (c south)) (c x) ≡ ZC.coHom-pt (n +' n)
      vanishes = cong (λ y → cup (ZA._-ₖ_ {n = n} (c y) (c south)) (c y))
          (sym (turn² x))
        ∙ old-vanish {F = F} n n (λ y → ZA._-ₖ_ {n = n} (c (turn y)) (c south))
            (λ y → c (turn y)) (ZA.rCancelₖ n (c south)) cN (turn x)

  private
    old-tFP : (Pre.F̃ , inl tt) →∙ ZC.coHomK-ptd 4
    old-tFP = Pre.Q→F̃ Old.c

    old-ttFP : (Pre.F̃ , inl tt) →∙ ZC.coHomK-ptd 8
    fst old-ttFP x = fst old-tFP x ⊙ₖ fst old-tFP x
    snd old-ttFP = ZL.⌣ₖ-0ₖ 4 4 (ZC.coHom-pt 4)

    old-c-square : (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd 8
    fst (old-c-square b) q = Old.c b .fst south ⊙ₖ Old.c b .fst q
    snd (old-c-square b) = cong (Old.c b .fst south ⊙ₖ_) (Old.c b .snd)
      ∙ ZL.⌣ₖ-0ₖ 4 4 (Old.c b .fst south)

  opaque
    old-square-raw : old-ttFP ≡ Pre.Q→F̃ old-c-square
    old-square-raw = isoFunInjective (Pre.IsoF̃Q {A = ZC.coHomK-ptd 8})
      old-ttFP (Pre.Q→F̃ old-c-square)
      (funExt λ b → →∙Homogeneous≡ (ZP.isHomogeneousKn 8)
        (funExt λ { north → old-square 4 (Old.c b .fst) (Old.c b .snd) north
                  ; south → old-square 4 (Old.c b .fst) (Old.c b .snd) south
                  ; (merid f i) → old-square 4 (Old.c b .fst) (Old.c b .snd) (merid f i)}))

  old-t : ZC.coHom 4 C
  old-t = ST.∣ (λ x → fst old-tFP (Pre.invFE x)) ∣₂

  old-Thom⁰ : GroupEquiv (ZA.coHomGr 0 B) (ZA.coHomGr 4 C)
  old-Thom⁰ = compGroupEquiv (Old.ϕ 0) (ZP.coHomGr≅coHomRedGr 3 (C , inl tt))

  old-Thom⁴ : GroupEquiv (ZA.coHomGr 4 B) (ZA.coHomGr 8 C)
  old-Thom⁴ = compGroupEquiv (Old.ϕ 4) (ZP.coHomGr≅coHomRedGr 7 (C , inl tt))

  old-constants : GroupEquiv ℤGroup (ZA.coHomGr 0 B)
  fst old-constants = fst constants
  snd old-constants = makeIsGroupHom (λ _ _ → refl)

  old-t-generator : GroupEquiv ℤGroup (ZA.coHomGr 4 C)
  old-t-generator = compGroupEquiv old-constants old-Thom⁰

  opaque
    old-Thom-square : old-t ⊙ old-t ≡ old-Thom⁴ .fst .fst Old.e
    old-Thom-square = cong ST.∣_∣₂ (funExt λ x →
      cong (λ f → fst f (Pre.invFE x)) old-square-raw)

  opaque
    old-cup-unit : (n : ℕ) (x : ZC.coHomK n)
      → ZCup._⌣ₖ_ {n = 0} {m = n} (pos 1) x ≡ x
    old-cup-unit = ZL.lUnit⌣ₖ

  private
    unitFamily : (n : ℕ) (c : (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd n)
      → (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd n
    fst (unitFamily n c b) q = ZCup._⌣ₖ_ {n = 0} {m = n} (pos 1) (c b .fst q)
    snd (unitFamily n c b) = cong (ZCup._⌣ₖ_ {n = 0} {m = n} (pos 1)) (c b .snd)
      ∙ ZL.⌣ₖ-0ₖ 0 n (pos 1)

  opaque
    realize-unit : (n : ℕ) (c : (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd n)
      → Pre.Q→F̃ (unitFamily n c) ≡ Pre.Q→F̃ c
    realize-unit n c = cong Pre.Q→F̃
      (funExt λ b → →∙Homogeneous≡ (ZP.isHomogeneousKn n)
        (funExt λ q → old-cup-unit n (c b .fst q)))

  module _ (n : ℕ)
    (qIso : Iso (Susp (P north)) (S₊ (suc n)))
    (qPoint : fun qIso north ≡ ptSn (suc n))
    (c : (b : B) → Susp∙ (P b) →∙ ZC.coHomK-ptd (suc n))
    (cPoint : c north .fst ≡ (λ x → ZG.genFunSpace (suc n) .fst (fun qIso x))) where
    private
      module M = ZG.Thom B∙ P Old.0-connB (suc n) qIso qPoint c cPoint

    opaque
      generic-Thom-unit :
        compGroupEquiv (M.ϕ 0) (ZP.coHomGr≅coHomRedGr n (C , inl tt)) .fst .fst
          ST.∣ (λ _ → pos 1) ∣₂
        ≡ ST.∣ (λ x → fst (Pre.Q→F̃ c) (Pre.invFE x)) ∣₂
      generic-Thom-unit = cong
        (λ (f : (Pre.F̃ , inl tt) →∙ ZC.coHomK-ptd (suc n)) →
          ST.∣ (λ x → fst f (Pre.invFE x)) ∣₂)
        (realize-unit (suc n) c)

  opaque
    old-t-generator-one : old-t-generator .fst .fst (pos 1) ≡ old-t
    old-t-generator-one = generic-Thom-unit 3 baseSphere refl Old.c Old.c-ptd

  -- Pullback, with its underlying function exposed for cup naturality.
  pull : ∀ {ℓ₁ ℓ₂} {X : Type ℓ₁} {Y : Type ℓ₂}
    (n : ℕ) → Iso X Y → GroupEquiv (ZA.coHomGr n Y) (ZA.coHomGr n X)
  fst (pull n f) = isoToEquiv (ST.setTruncIso (domIso (invIso f)))
  snd (pull n f) = makeIsGroupHom
    (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ _ → refl))

  H : Type
  H = HI.HopfInvariantPush 2 (fst ν-map)

  old-restriction : GroupEquiv (ZA.coHomGr 4 C) (ZA.coHomGr 4 B)
  old-restriction = compGroupEquiv (pull 4 cofibreSphere)
    (compGroupEquiv
      (GroupIso→GroupEquiv (HI.HIPSphereCohomIso 2 ν-map ,
        ZA.coHomMorph 4 inr .snd))
      (pull 4 baseSphere))

  old-e-generator : GroupEquiv ℤGroup (ZA.coHomGr 4 B)
  old-e-generator = compGroupEquiv old-t-generator old-restriction

  opaque
    old-restriction-t : old-restriction .fst .fst old-t ≡ Old.e
    old-restriction-t = cong ST.∣_∣₂ (funExt λ b →
      cong (λ b → Old.c b .fst south) (ret baseSphere b))

    old-e-generator-one : old-e-generator .fst .fst (pos 1) ≡ Old.e
    old-e-generator-one = cong (old-restriction .fst .fst) old-t-generator-one
      ∙ old-restriction-t

  old-square-generator : GroupEquiv ℤGroup (ZA.coHomGr 8 C)
  old-square-generator = compGroupEquiv old-e-generator old-Thom⁴

  opaque
    old-square-generator-one : old-square-generator .fst .fst (pos 1) ≡ old-t ⊙ old-t
    old-square-generator-one = cong (old-Thom⁴ .fst .fst) old-e-generator-one
      ∙ sym old-Thom-square

  opaque
    pull-cup : ∀ {ℓ₁ ℓ₂} {X : Type ℓ₁} {Y : Type ℓ₂}
      (n m : ℕ) (f : Iso X Y) (x : ZC.coHom n Y) (y : ZC.coHom m Y)
      → pull (n +' m) f .fst .fst (ZCup._⌣_ {n = n} {m = m} x y)
        ≡ ZCup._⌣_ {n = n} {m = m} (pull n f .fst .fst x) (pull m f .fst .fst y)
    pull-cup n m f = ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
      (λ _ _ → refl)

    negative-cup : ∀ {ℓ} {X : Type ℓ} (n m : ℕ)
      (x : ZC.coHom n X) (y : ZC.coHom m X)
      → ZCup._⌣_ {n = n} {m = m} (ZA.-ₕ_ {n = n} x) (ZA.-ₕ_ {n = m} y)
        ≡ ZCup._⌣_ {n = n} {m = m} x y
    negative-cup = ZL.-ₕDistₗᵣ

    erase-degree : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (p : n ≡ n) (x : ZC.coHom n X)
      → subst (λ k → ZC.coHom k X) p x ≡ x
    erase-degree {X = X} n p x =
      cong (λ p → subst (λ k → ZC.coHom k X) p x) (isSetℕ n n p refl)
      ∙ transportRefl x

  private
    _⊙H_ : ZC.coHom 4 H → ZC.coHom 4 H → ZC.coHom 8 H
    _⊙H_ = ZCup._⌣_ {n = 4} {m = 4}

    τ : ZC.coHom 4 H
    τ = pull 4 cofibreSphere .fst .fst old-t

    γ₄ : GroupEquiv ℤGroup (ZA.coHomGr 4 H)
    γ₄ = compGroupEquiv old-t-generator (pull 4 cofibreSphere)

    γ₈ : GroupEquiv ℤGroup (ZA.coHomGr 8 H)
    γ₈ = compGroupEquiv old-square-generator (pull 8 cofibreSphere)

    α : ZC.coHom 4 H
    α = HI.Hopfα 2 ν-map

    αIso : GroupEquiv (ZA.coHomGr 4 H) ℤGroup
    αIso = GroupIso→GroupEquiv (HI.Hopfα-Iso 2 ν-map)

    βIso : GroupEquiv (ZA.coHomGr 8 H) ℤGroup
    βIso = GroupIso→GroupEquiv (HI.Hopfβ-Iso 2 ν-map)

  opaque
    γ₄-one : γ₄ .fst .fst (pos 1) ≡ τ
    γ₄-one = cong (pull 4 cofibreSphere .fst .fst) old-t-generator-one

    γ₈-one : γ₈ .fst .fst (pos 1) ≡ τ ⊙H τ
    γ₈-one = cong (pull 8 cofibreSphere .fst .fst) old-square-generator-one
      ∙ pull-cup 4 4 cofibreSphere old-t old-t

  opaque
    generators-sign : ∀ {ℓ} (G : Group ℓ)
      (g : GroupEquiv ℤGroup G) (h : GroupEquiv G ℤGroup)
      (a t : fst G) → g .fst .fst (pos 1) ≡ t → h .fst .fst a ≡ pos 1
      → (a ≡ t) Sum.⊎ (a ≡ GroupStr.inv (snd G) t)
    generators-sign G g h a t g-one ha = cases
      (groupEquivPresGen G h a (Sum.inl ha) (invGroupEquiv g))
      where
      cases : (invEq (fst g) a ≡ pos 1) Sum.⊎ (invEq (fst g) a ≡ -1)
        → (a ≡ t) Sum.⊎ (a ≡ GroupStr.inv (snd G) t)
      cases (Sum.inl p) = Sum.inl (sym (secEq (fst g) a)
        ∙ cong (g .fst .fst) p ∙ g-one)
      cases (Sum.inr p) = Sum.inr (sym (secEq (fst g) a)
        ∙ cong (g .fst .fst) p
        ∙ IsGroupHom.presinv (snd g) (pos 1)
        ∙ cong (GroupStr.inv (snd G)) g-one)

    generator-abs : ∀ {ℓ} (G : Group ℓ) (g : GroupEquiv ℤGroup G)
      (b : fst G) → g .fst .fst (pos 1) ≡ b
      → (h : GroupEquiv G ℤGroup) → abs (h .fst .fst b) ≡ 1
    generator-abs G g b gb h = ⊎→abs _ 1
      (groupEquivPresGen G (invGroupEquiv g) b
        (Sum.inl (cong (invEq (fst g)) (sym gb) ∙ retEq (fst g) (pos 1))) h)

    signed-square : ∀ {ℓ} {X : Type ℓ} (n : ℕ) (a t : ZC.coHom n X)
      → (a ≡ t) Sum.⊎ (a ≡ ZA.-ₕ_ {n = n} t)
      → ZCup._⌣_ {n = n} {m = n} a a ≡ ZCup._⌣_ {n = n} {m = n} t t
    signed-square n a t (Sum.inl p) = cong₂ (ZCup._⌣_ {n = n} {m = n}) p p
    signed-square n a t (Sum.inr p) = cong₂ (ZCup._⌣_ {n = n} {m = n}) p p
      ∙ negative-cup n n t t

  opaque
    Hopf-alpha-sign : (n : ℕ)
      (f : S₊∙ (3 + n + n) →∙ S₊∙ (2 + n))
      (g : GroupEquiv ℤGroup (ZA.coHomGr (2 + n) (HI.HopfInvariantPush n (fst f))))
      (t : ZC.coHom (2 + n) (HI.HopfInvariantPush n (fst f)))
      → g .fst .fst (pos 1) ≡ t
      → (HI.Hopfα n f ≡ t) Sum.⊎ (HI.Hopfα n f ≡ ZA.-ₕ_ {n = 2 + n} t)
    Hopf-alpha-sign n f g t g-one =
      generators-sign (ZA.coHomGr (2 + n) (HI.HopfInvariantPush n (fst f)))
        g (GroupIso→GroupEquiv (HI.Hopfα-Iso n f)) (HI.Hopfα n f) t g-one
        (HI.Hopfα-Iso-α n f)

  opaque
    α-sign : (α ≡ τ) Sum.⊎ (α ≡ ZA.-ₕ_ {n = 4} τ)
    α-sign = Hopf-alpha-sign 2 ν-map γ₄ τ γ₄-one

    α-square : α ⊙H α ≡ τ ⊙H τ
    α-square = signed-square 4 α τ α-sign

    β-square-abs : abs (βIso .fst .fst (τ ⊙H τ)) ≡ 1
    β-square-abs = generator-abs (ZA.coHomGr 8 H) γ₈ (τ ⊙H τ) γ₈-one βIso

  opaque
    HopfOne-map : abs (HI.HopfInvariant 2 ν-map) ≡ 1
    HopfOne-map = cong abs (cong (βIso .fst .fst)
      (erase-degree 8 (λ i → suc (suc (suc (+-suc 2 2 i)))) (α ⊙H α)
        ∙ α-square)) ∙ β-square-abs

open import Cubical.Data.Int using (abs)

opaque
  HopfOne-ν₄ : abs (HI.HopfInvariant-π' 2 ν₄) ≡ 1
  HopfOne-ν₄ = LibraryNormalization.HopfOne-map

  -- This statement matches the Endgame parameter, including its pointing.
  HopfOne : abs (HI.HopfInvariant-π' 2 ST.∣ ν₄∙ ∣₂) ≡ 1
  HopfOne = cong (λ v → abs (HI.HopfInvariant-π' 2 v)) (sym ν₄-class)
    ∙ HopfOne-ν₄
