{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.LInput where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Univalence
open import Cubical.Foundations.Transport
open import Cubical.Foundations.Path
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Structures.Pointed using (pointed-sip)
open import Cubical.Data.Nat using (ℕ ; suc)
open import Cubical.Data.Sigma
open import Cubical.HITs.Susp
open import Cubical.HITs.Sn using (S₊ ; S₊∙ ; IsoSucSphereSusp ; IsoSucSphereSusp∙)
open import Cubical.HITs.Sn.Multiplication using (sphere→Join)
open import Cubical.HITs.SetTruncation using (∣_∣₂)
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.LES
open import Cubical.Homotopy.Group.SuspensionMap
open import Cubical.Homotopy.WhiteheadProducts.Base
open import Cubical.Homotopy.WhiteheadProducts.Generalised.Join.Base
  using (isConst-Susp·w)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom)

open import Quaternion.Instance using (S³' ; one ; µ ; µ-lUnit ; µ-rUnit)
open import Geometry.QuaternionCoordinates using (leftEquiv ; rightEquiv)
open import Annihilator.QuaternionicHopf using (HopfFam)

open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (Unit ; tt)
open import Cubical.Data.Int using (ℤ ; pos ; isSetℤ)
import Cubical.Data.Nat as N
import Cubical.HITs.SetTruncation as ST
open import Cubical.HITs.Pushout
open import Cubical.ZCohomology.Base using (coHom ; coHomK ; coHomK-ptd)
open import Cubical.ZCohomology.GroupStructure using (0ₖ ; 0ₕ)
open import Cubical.ZCohomology.Properties using (coHomPointedElim)
open import Cubical.ZCohomology.RingStructure.CupProduct using (_⌣_ ; _⌣ₖ_)
open import Cubical.ZCohomology.RingStructure.RingLaws using (⌣ₖ-0ₖ)
open import Cubical.Homotopy.HopfInvariant.Base
  using (HopfInvariant ; HopfInvariant-π' ; HopfInvariantPush ; Hopfα ; Hopfβ-Iso)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)

------------------------------------------------------------------------
-- L1: the actual fibre and the level-zero calculation from paper §1–2.

X : Pointed ℓ-zero
X = S³' , one

B : Pointed ℓ-zero
B = Susp∙ S³'

T : Pointed ℓ-zero
T = Σ (Susp S³') HopfFam , (north , one)

pr : T →∙ B
pr = fst , refl

fibre≃X : ΩLES.fibf pr ≃∙ X
fibre≃X = isoToEquiv (invIso (fiberProjIso (Susp S³') HopfFam north))
         , transportRefl one

monodromy : Ω B →∙ X
monodromy = (λ γ → subst HopfFam γ one) , transportRefl one

σ : X →∙ Ω B
σ = toSuspPointed X

opaque
  homogeneousX : isHomogeneous X
  homogeneousX x = pointed-sip X (S³' , x) (leftEquiv x , µ-rUnit x)

  right-one-inverse : (x : S³') → invEq (rightEquiv one) x ≡ x
  right-one-inverse x =
    sym (cong (invEq (rightEquiv one)) (µ-rUnit x))
    ∙ retEq (rightEquiv one) x

  monodromy-σ : (x : S³') → fst monodromy (fst σ x) ≡ x
  monodromy-σ x =
    substComposite HopfFam (merid x) (sym (merid one)) one
    ∙ cong (subst HopfFam (sym (merid one))) (uaβ (rightEquiv x) one)
    ∙ ~uaβ (rightEquiv one) (µ one x)
    ∙ cong (invEq (rightEquiv one)) (µ-lUnit x)
    ∙ right-one-inverse x

  monodromy-section : monodromy ∘∙ σ ≡ idfun∙ X
  monodromy-section = →∙Homogeneous≡ homogeneousX (funExt monodromy-σ)

  -- This is the library boundary at level zero, not a replacement boundary.
  boundary-zero :
    (≃∙map fibre≃X ∘∙ ΩLES.ΩB→Ω^fibf pr 0) ≡ monodromy
  boundary-zero = →∙Homogeneous≡ homogeneousX
    (funExt λ γ → cong (λ p → subst HopfFam p one) (sym (lUnit γ)))

  -- Looping the proven pointed section.  The separate comparison with
  -- the stock higher LES boundary is proved in the signs section below.
  looped-monodromy-section :
    (Ω^→ 6 monodromy ∘∙ Ω^→ 6 σ) ≡ Ω^→ 6 (idfun∙ X)
  looped-monodromy-section =
    sym (Ω^→∘∙ 6 monodromy σ) ∙ cong (Ω^→ 6) monodromy-section

-- Explicit degrees: πGr 5 is π₆, and πGr 6 is π₇.
boundary₇ : GroupHom (πGr 6 B) (πGr 5 X)
boundary₇ = compGroupHom (πLES.B→fib pr 5) (πHom 5 (≃∙map fibre≃X))

suspension₆ : π 6 X → π 7 B
suspension₆ = suspMapπ 6

------------------------------------------------------------------------
-- L2: the library's Whitehead square, and its actual suspension.

whiteheadSquare₄ : S₊∙ 7 →∙ S₊∙ 4
whiteheadSquare₄ = [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ]

opaque
  -- The collapsed-south-pole convention of suspMap is pointed homotopic
  -- to the ordinary suspension.  This comparison has no degree sign.
  suspMap≡suspFun : ∀ {ℓ} {A : Pointed ℓ} (n : ℕ)
    (f : S₊∙ (suc n) →∙ A) → suspMap n f ≡ suspFun∙ (fst f)
  suspMap≡suspFun {A = A} n f = ΣPathP
    ((funExt λ { north → refl
               ; south → merid (pt A)
               ; (merid a i) j →
                   compPath-filler (merid (fst f a))
                     (sym (merid (pt A))) (~ j) i }) , refl)

  suspend-whiteheadSquare₄ :
    suspFun∙ (fst whiteheadSquare₄) ≡ const∙ (S₊∙ 8) (S₊∙ 5)
  suspend-whiteheadSquare₄ =
    suspFun∙Comp (fst [ idfun∙ (S₊∙ 4) ∣ idfun∙ (S₊∙ 4) ]-pre)
                 (sphere→Join 3 3)
    ∙ cong (λ h → suspFun∙ (fst h) ∘∙ suspFun∙ (sphere→Join 3 3))
        ([∣]-pre≡[∣]-pre' (idfun∙ (S₊∙ 4)) (idfun∙ (S₊∙ 4)))
    ∙ cong (_∘∙ suspFun∙ (sphere→Join 3 3))
        (isConst-Susp·w (S₊∙ 3) (S₊∙ 3)
          (idfun∙ (S₊∙ 4) ∘∙
            (Iso.inv (IsoSucSphereSusp 3) , IsoSucSphereSusp∙ 3))
          (idfun∙ (S₊∙ 4) ∘∙
            (Iso.inv (IsoSucSphereSusp 3) , IsoSucSphereSusp∙ 3)))
    ∙ ΣPathP (refl , sym (rUnit refl))

  L2-pointed : suspMap 6 whiteheadSquare₄ ≡ const∙ (S₊∙ 8) (S₊∙ 5)
  L2-pointed = suspMap≡suspFun 6 whiteheadSquare₄ ∙ suspend-whiteheadSquare₄

  L2 : suspMapπ' 6 ∣ whiteheadSquare₄ ∣₂ ≡ 1π' 8 {A = S₊∙ 5}
  L2 = cong ∣_∣₂ L2-pointed

------------------------------------------------------------------------
-- L3: cup squares on suspensions and cofibre/suspension interchange.

opaque
  -- The co-H-space argument in loop coordinates: move the diagonal
  -- of the square to its two edges, where one cup factor is zero.
  cup₄-loop-zero : (p : 0ₖ 4 ≡ 0ₖ 4)
    → cong₂ (_⌣ₖ_ {n = 4} {m = 4}) p p ≡ refl
  cup₄-loop-zero p =
    cong₂Funct (_⌣ₖ_ {n = 4} {m = 4}) p p
    ∙ cong₂ _∙_ (λ j i → ⌣ₖ-0ₖ 4 4 (p i) j) refl
    ∙ sym (rUnit refl)

  suspension-square-zero : (Y : Pointed ℓ-zero)
    → (x : coHom 4 (Susp (typ Y))) → x ⌣ x ≡ 0ₕ 8
  suspension-square-zero Y = coHomPointedElim 3 north
    (λ _ → ST.squash₂ _ _)
    λ f f₀ →
      sym (cong (λ h → ∣ fst h ∣₂ ⌣ ∣ fst h ∣₂)
        (Iso.sec (ΩSuspAdjointIso {A = Y} {B = coHomK-ptd 4}) (f , f₀)))
      ∙ cong ∣_∣₂ (funExt (null-square (fromSusp→toΩ (f , f₀))))
    where
    null-square : (h : Y →∙ Ω (coHomK-ptd 4))
      → (z : Susp (typ Y))
      → fst (toΩ→fromSusp h) z ⌣ₖ fst (toΩ→fromSusp h) z ≡ 0ₖ 8
    null-square h north = refl
    null-square h south = refl
    null-square h (merid y i) j = cup₄-loop-zero (fst h y) j i

-- Instantiate the pushout 3×3 lemma.  The middle horizontal row is
-- Unit ← A → D; the other two rows are Unit ← Unit → Unit.
private
  module CofibreSuspension {A D : Type} (f : A → D) where
    open 3x3-span

    grid : 3x3-span
    A00 grid = Unit
    A02 grid = Unit
    A04 grid = Unit
    A20 grid = Unit
    A22 grid = A
    A24 grid = D
    A40 grid = Unit
    A42 grid = Unit
    A44 grid = Unit
    f10 grid = λ _ → tt
    f12 grid = λ _ → tt
    f14 grid = λ _ → tt
    f30 grid = λ _ → tt
    f32 grid = λ _ → tt
    f34 grid = λ _ → tt
    f01 grid = λ _ → tt
    f21 grid = λ _ → tt
    f41 grid = λ _ → tt
    f03 grid = λ _ → tt
    f23 grid = f
    f43 grid = λ _ → tt
    H11 grid = λ _ → refl
    H13 grid = λ _ → refl
    H31 grid = λ _ → refl
    H33 grid = λ _ → refl

    unit-column : Iso (A□0 grid) Unit
    unit-column = compIso PushoutSuspIsoSusp (invIso UnitIsoSuspUnit)

    unit-row : Iso (Pushout (idfun Unit) (idfun Unit)) Unit
    unit-row = PushoutAlongEquiv (idEquiv Unit) (idfun Unit)

    right-square : Iso.fun PushoutSuspIsoSusp ∘ f□3 grid
      ≡ suspFun f ∘ Iso.fun PushoutSuspIsoSusp
    right-square = funExt λ
      { (inl tt) → refl
      ; (inr tt) → refl
      ; (push a i) j →
          PushoutSusp→Susp
            (doubleCompPath-filler refl (push (f a)) refl (~ j) i) }

    columns : Iso (A□○ grid) (cofib (suspFun f))
    columns = pushoutIso (f□1 grid) (f□3 grid) (λ _ → tt) (suspFun f)
      PushoutSusp≃Susp (isoToEquiv unit-column) PushoutSusp≃Susp
      refl right-square

    rows : Iso (A○□ grid) (Susp (cofib f))
    rows = compIso
      (pushoutIso (f1□ grid) (f3□ grid) (λ _ → tt) (λ _ → tt)
        (idEquiv (cofib f)) (isoToEquiv unit-row) (isoToEquiv unit-row)
        refl refl)
      PushoutSuspIsoSusp

opaque
  cofibre-suspension : {A D : Type} (f : A → D)
    → Iso (cofib (suspFun f)) (Susp (cofib f))
  cofibre-suspension f =
    compIso (invIso (CofibreSuspension.columns f))
      (compIso (3x3-span.3x3-Iso (CofibreSuspension.grid f))
               (CofibreSuspension.rows f))

  suspended-cofibre-square-zero : (f : S₊∙ 6 →∙ S₊∙ 3)
    → (x : coHom 4 (cofib (suspFun (fst f)))) → x ⌣ x ≡ 0ₕ 8
  suspended-cofibre-square-zero f =
    subst (λ C → (x : coHom 4 C) → x ⌣ x ≡ 0ₕ 8)
      (sym (isoToPath (cofibre-suspension (fst f))))
      (suspension-square-zero (cofib (fst f) , inl tt))

  HopfInvariant-suspFun-zero : (f : S₊∙ 6 →∙ S₊∙ 3)
    → HopfInvariant 2 (suspFun∙ (fst f)) ≡ pos 0
  HopfInvariant-suspFun-zero f =
    cong (Iso.fun (fst (Hopfβ-Iso 2 (suspFun∙ (fst f)))))
      (cong (subst (λ d → coHom d C) degree-path)
         (suspended-cofibre-square-zero f (Hopfα 2 (suspFun∙ (fst f))))
       ∙ fromPathP (λ i → 0ₕ {A = C} (degree-path i)))
    ∙ IsGroupHom.pres1 (snd (Hopfβ-Iso 2 (suspFun∙ (fst f))))
    where
    C : Type
    C = HopfInvariantPush 2 (suspFun (fst f))

    degree-path : 8 ≡ 8
    degree-path i = suc (suc (suc (N.+-suc 2 2 i)))

  L3-pointed : (f : S₊∙ 6 →∙ S₊∙ 3)
    → HopfInvariant 2 (suspMap 5 f) ≡ pos 0
  L3-pointed f = cong (HopfInvariant 2) (suspMap≡suspFun 5 f)
               ∙ HopfInvariant-suspFun-zero f

  -- π' 6 = the carrier of π'Gr 5; the output of suspension is π' 7.
  L3 : (x : π' 6 (S₊∙ 3)) → HopfInvariant-π' 2 (suspMapπ' 5 x) ≡ pos 0
  L3 = ST.elim (λ _ → isProp→isSet (isSetℤ _ _)) L3-pointed

------------------------------------------------------------------------
-- Higher LES signs.  Each use of ΩFibreIso interchanges two loop
-- coordinates.  sym≡flipSquare identifies that interchange with inverse.

private
  reverseLoop : {Y : Pointed ℓ-zero} → Ω Y →∙ Ω Y
  reverseLoop = sym , refl

  insertLoop : {P Q : Pointed ℓ-zero} (f : P →∙ Q)
    → Ω Q →∙ ΩLES.fibf f
  insertLoop f = ΩLES.ΩB→fibΩ^f f 0

  unloopFibre : {P Q : Pointed ℓ-zero} (f : P →∙ Q)
    → ΩLES.fibf (Ω→ f) →∙ Ω (ΩLES.fibf f)
  unloopFibre f = Iso.inv (ΩFibreIso f) , ΩFibreIso⁻∙ f

  opaque
    loop-map-inverse : {P Q : Pointed ℓ-zero} (f : P →∙ Q)
      → (p : typ (Ω P)) → fst (Ω→ f) (sym p) ≡ sym (fst (Ω→ f) p)
    loop-map-inverse {P} {Q} =
      →∙J (λ q f → (p : typ (Ω P))
        → fst (Ω→ f) (sym p) ≡ sym (fst (Ω→ f) p))
        (λ f p → sym (rUnit (cong f (sym p)))
                ∙ cong sym (rUnit (cong f p)))

    loop-reverse : {Y : Pointed ℓ-zero}
      → Ω→ (reverseLoop {Y = Y}) ≡ reverseLoop {Y = Ω Y}
    loop-reverse = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p → sym (rUnit (cong sym p)) ∙ sym (sym≡cong-sym p))

    loop-id : {Y : Pointed ℓ-zero}
      → Ω→ (idfun∙ Y) ≡ idfun∙ (Ω Y)
    loop-id = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p → sym (rUnit p))

    fibre-loop-step : {P Q : Pointed ℓ-zero} (f : P →∙ Q)
      → isHomogeneous (ΩLES.fibf f)
      → (unloopFibre f ∘∙ insertLoop (Ω→ f))
       ≡ (Ω→ (insertLoop f) ∘∙ reverseLoop)
    fibre-loop-step {P} {Q} =
      →∙J (λ q f → isHomogeneous (ΩLES.fibf f)
        → (unloopFibre f ∘∙ insertLoop (Ω→ f))
         ≡ (Ω→ (insertLoop f) ∘∙ reverseLoop)) ind
      where
      ind : (f : typ P → typ Q)
        → let f∙ : P →∙ (typ Q , f (pt P))
              f∙ = f , refl
          in (hom : isHomogeneous (ΩLES.fibf f∙))
           → (unloopFibre f∙ ∘∙ insertLoop (Ω→ f∙))
            ≡ (Ω→ (insertLoop f∙) ∘∙ reverseLoop)
      ind f hom = →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ p →
          (λ j i → pt P , ←∙∙lCancel-refl-refl p j i)
          ∙ cong (cong (fst strict)) (sym (sym≡flipSquare p))
          ∙ rUnit (cong (fst strict) (sym p))
          ∙ cong (λ h → fst (Ω→ h) (sym p)) (sym insert-strict))
        where
        f∙ : P →∙ (typ Q , f (pt P))
        f∙ = f , refl

        strict : Ω (typ Q , f (pt P)) →∙ ΩLES.fibf f∙
        strict = (λ p → pt P , p) , refl

        insert-strict : insertLoop f∙ ≡ strict
        insert-strict = →∙Homogeneous≡ hom
          (funExt λ p → ΣPathP (refl , sym (lUnit p)))

    homogeneous-fibres : (n : ℕ) → isHomogeneous (ΩLES.fibΩ^f pr n)
    homogeneous-fibres 0 =
      subst isHomogeneous (sym (ua∙ (fst fibre≃X) (snd fibre≃X))) homogeneousX
    homogeneous-fibres (suc n) = isHomogeneousΩ^→fib n pr

    boundary-step : (n : ℕ)
      → ΩLES.ΩB→Ω^fibf pr (suc n)
       ≡ (Ω→ (ΩLES.ΩB→Ω^fibf pr n) ∘∙ reverseLoop)
    boundary-step n = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p →
        cong (fst (Ω→ (≃∙map (Ω^Fibre≃∙⁻ n pr))))
          (funExt⁻ (cong fst (fibre-loop-step (Ω^→ n pr) (homogeneous-fibres n))) p)
        ∙ sym (Ω→∘ (≃∙map (Ω^Fibre≃∙⁻ n pr))
                    (ΩLES.ΩB→fibΩ^f pr n) (sym p)))

  transportedBoundary : (n : ℕ) → (Ω^ (suc n)) B →∙ (Ω^ n) X
  transportedBoundary n =
    Ω^→ n (≃∙map fibre≃X) ∘∙ ΩLES.ΩB→Ω^fibf pr n

  boundarySuspension : (n : ℕ) → (Ω^ n) X →∙ (Ω^ n) X
  boundarySuspension n = transportedBoundary n ∘∙ suspMapΩ∙ n

  boundarySign : (n : ℕ) → (Ω^ n) X →∙ (Ω^ n) X
  boundarySign 0 = idfun∙ X
  boundarySign (suc n) = reverseLoop ∘∙ Ω→ (boundarySign n)

  opaque
    boundarySuspension-zero : boundarySuspension 0 ≡ idfun∙ X
    boundarySuspension-zero =
      cong (_∘∙ σ) boundary-zero ∙ monodromy-section

    boundarySuspension-step : (n : ℕ)
      → boundarySuspension (suc n)
       ≡ (reverseLoop ∘∙ Ω→ (boundarySuspension n))
    boundarySuspension-step n = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p →
        cong (fst (Ω→ (Ω^→ n (≃∙map fibre≃X))))
          (funExt⁻ (cong fst (boundary-step n)) (fst (suspMapΩ∙ (suc n)) p))
        ∙ sym (Ω→∘ (Ω^→ n (≃∙map fibre≃X)) (ΩLES.ΩB→Ω^fibf pr n)
                    (sym (fst (suspMapΩ∙ (suc n)) p)))
        ∙ loop-map-inverse (transportedBoundary n) (fst (suspMapΩ∙ (suc n)) p)
        ∙ cong sym (sym (Ω→∘ (transportedBoundary n) (suspMapΩ∙ n) p)))

    boundarySuspension-sign : (n : ℕ) → boundarySuspension n ≡ boundarySign n
    boundarySuspension-sign 0 = boundarySuspension-zero
    boundarySuspension-sign (suc n) = boundarySuspension-step n
      ∙ cong (λ h → reverseLoop ∘∙ Ω→ h) (boundarySuspension-sign n)

    -- Two successive transpositions cancel.  In double loops, reversing
    -- either coordinate induces the same pointed map (loop-reverse).
    boundarySign-two : (n : ℕ)
      → boundarySign (suc (suc n)) ≡ Ω→ (Ω→ (boundarySign n))
    boundarySign-two n = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ p →
        cong sym (Ω→∘ (reverseLoop {Y = (Ω^ n) X}) (Ω→ (boundarySign n)) p)
        ∙ cong sym (funExt⁻ (cong fst (loop-reverse {Y = (Ω^ n) X}))
                      (fst (Ω→ (Ω→ (boundarySign n))) p)))

    boundarySign-two-id : (n : ℕ) → boundarySign n ≡ idfun∙ ((Ω^ n) X)
      → boundarySign (suc (suc n)) ≡ idfun∙ ((Ω^ (suc (suc n))) X)
    boundarySign-two-id n h = boundarySign-two n
      ∙ cong (λ k → Ω→ (Ω→ k)) h
      ∙ cong Ω→ (loop-id {Y = (Ω^ n) X})
      ∙ loop-id {Y = (Ω^ (suc n)) X}

    boundarySuspension-six : boundarySuspension 6 ≡ idfun∙ ((Ω^ 6) X)
    boundarySuspension-six = boundarySuspension-sign 6
      ∙ boundarySign-two-id 4 (boundarySign-two-id 2 (boundarySign-two-id 0 refl))

opaque
  -- L1 uses the stock πLES boundary, transported through fibre≃X,
  -- and the stock suspMapπ.  Six transpositions give the positive sign.
  L1 : (x : π 6 X) → fst boundary₇ (suspension₆ x) ≡ x
  L1 = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    (λ p → cong ∣_∣₂ (funExt⁻ (cong fst boundarySuspension-six) p))

  L1-function : (fst boundary₇ ∘ suspension₆) ≡ idfun (π 6 X)
  L1-function = funExt L1
