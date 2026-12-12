{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMap; Ωσ→suspMap; suspMapΩ-connected)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Sphere.Moore using (M₄; M₄∙; incl∙; q∙; deg2∙; M1;
  pointed-class-equal; M2′-restriction)
open import Sphere.MooreTwo public
  using (M′; M′∙; deg2₃∙; M₄-suspension; fromSuspM′; toSuspM′; twoM₄)
open import Sphere.MooreTwo using (suspMap-normalize)
open import Sphere.Assembly using (π₄M₄-double-zero; module MooreCone; module MooreExact)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
import Cubical.Data.Bool as Bool
import Cubical.Data.Empty as Empty
open import Cubical.Data.Int using (ℤ; pos; isIntegralℤ)
import Cubical.Data.Int as Int
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ≅ℤ)
open import Cubical.Homotopy.Group.Pi3S2 using (π₂S³-gen-by-HopfMap)
open import Cubical.Homotopy.HopfInvariant.HopfMap using (HopfMap)
open import Cubical.Homotopy.Group.SuspensionMap
  using (suspMapπ'; suspMapπ'Hom; isSurjectiveSuspMap)
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/2≅Bool)
open import Cubical.Algebra.Group.ZAction
  using (_ℤ[_]·_; characGroupHomℤ; homPresℤ·; rUnitℤ·)
open import Pi5S3.Sequence using (π₅S⁴≅ℤ/2)

-- A3, before truncation: precomposition by a suspension preserves
-- the co-H sum. This is suspension induction, with the library's
-- Ω∘∙σ-comp supplying exactly the meridian naturality square.
opaque
  suspension-precompose-sum : (A B Y : Pointed₀)
    (f g : Susp∙ (typ B) →∙ Y) (b : A →∙ B)
    → (·Susp B f g ∘∙ suspFun∙ (fst b))
      ≡ ·Susp A (f ∘∙ suspFun∙ (fst b)) (g ∘∙ suspFun∙ (fst b))
  suspension-precompose-sum A B Y f g b = ΣPathP (funExt hom , sym (rUnit refl))
    where
    hom : (x : Susp (typ A))
      → fst (·Susp B f g ∘∙ suspFun∙ (fst b)) x
      ≡ fst (·Susp A (f ∘∙ suspFun∙ (fst b)) (g ∘∙ suspFun∙ (fst b))) x
    hom north = refl
    hom south = refl
    hom (merid a j) i = cong₂ _∙_
      (cong (λ h → fst h a) (Ω∘∙σ-comp f b))
      (cong (λ h → fst h a) (Ω∘∙σ-comp g b)) i j

  M′-connected : isConnected 4 M′
  M′-connected = isConnectedCofib 2
    (isConnectedFunCancel' (fst deg2₃∙) (λ _ → tt) 3
      (isConnected→isConnectedFun 4 (sphereConnected 3))
      (isConnected→isConnectedFun 3 (isConnectedSubtr 3 1 (sphereConnected 3))))

  from-to : fromSuspM′ ∘∙ toSuspM′ ≡ idfun∙ M₄∙
  from-to = fst (≃∙→ret/sec∙ M₄-suspension)

  to-from : toSuspM′ ∘∙ fromSuspM′ ≡ idfun∙ (Susp∙ M′)
  to-from = snd (≃∙→ret/sec∙ M₄-suspension)

-- All degrees are explicit: n indexes π_{n+2} in this helper.
SuspensionRepresentative : (n : ℕ) (b : S₊∙ (suc (suc n)) →∙ M₄∙) → Type₀
SuspensionRepresentative n b =
  Σ[ a ∈ (S₊∙ (suc n) →∙ M′∙) ] (fromSuspM′ ∘∙ suspFun∙ (fst a) ≡ b)

opaque
  suspension-representative : (n : ℕ)
    → isConnectedFun 1 (suspMap {A = M′∙} n)
    → (b : S₊∙ (suc (suc n)) →∙ M₄∙)
    → PT.∥ SuspensionRepresentative n b ∥₁
  suspension-representative n conn b = PT.map convert
    (isConnectedSuc→isSurjection conn (toSuspM′ ∘∙ b))
    where
    convert : Σ[ a ∈ (S₊∙ (suc n) →∙ M′∙) ]
      (suspMap n a ≡ toSuspM′ ∘∙ b) → SuspensionRepresentative n b
    convert (a , p) = a ,
      cong (fromSuspM′ ∘∙_) (sym (suspMap-normalize n a) ∙ p)
      ∙ sym (∘∙-assoc fromSuspM′ toSuspM′ b)
      ∙ cong (_∘∙ b) from-to ∙ ∘∙-idʳ b

  suspension-representative₆ : (b : S₊∙ 6 →∙ M₄∙)
    → PT.∥ SuspensionRepresentative 4 b ∥₁
  suspension-representative₆ = suspension-representative 4
    (transport (λ i → isConnectedFun 1 (Ωσ→suspMap {A = M′∙} 4 i))
      (suspMapΩ-connected 2 5 M′-connected))

  suspension-representative₄ : (b : S₊∙ 4 →∙ M₄∙)
    → PT.∥ SuspensionRepresentative 2 b ∥₁
  suspension-representative₄ = suspension-representative 2
    (isConnectedFunSubtr 1 2 (suspMap {A = M′∙} 2)
      (transport (λ i → isConnectedFun 3 (Ωσ→suspMap {A = M′∙} 2 i))
        (suspMapΩ-connected 2 3 M′-connected)))

  two-on-suspension : (n : ℕ) (a : S₊∙ (suc n) →∙ M′∙)
    → twoM₄ ∘∙ (fromSuspM′ ∘∙ suspFun∙ (fst a))
      ≡ ∙Π (fromSuspM′ ∘∙ suspFun∙ (fst a))
             (fromSuspM′ ∘∙ suspFun∙ (fst a))
  two-on-suspension n a =
    ∘∙-assoc (·Susp M′∙ fromSuspM′ fromSuspM′) toSuspM′
      (fromSuspM′ ∘∙ suspFun∙ (fst a))
    ∙ cong (·Susp M′∙ fromSuspM′ fromSuspM′ ∘∙_)
      (sym (∘∙-assoc toSuspM′ fromSuspM′ (suspFun∙ (fst a)))
        ∙ cong (_∘∙ suspFun∙ (fst a)) to-from ∙ ∘∙-idʳ (suspFun∙ (fst a)))
    ∙ suspension-precompose-sum (S₊∙ (suc n)) M′∙ M₄∙ fromSuspM′ fromSuspM′ a

  two-composition₆ : (b : S₊∙ 6 →∙ M₄∙)
    → ST.∣ twoM₄ ∘∙ b ∣₂ ≡ ·π' 5 ST.∣ b ∣₂ ST.∣ b ∣₂
  two-composition₆ b = PT.rec (ST.squash₂ _ _)
    (λ { (a , p) → cong ST.∣_∣₂
      (cong (twoM₄ ∘∙_) (sym p) ∙ two-on-suspension 4 a ∙ cong₂ ∙Π p p) })
    (suspension-representative₆ b)

  two-composition₄ : (b : S₊∙ 4 →∙ M₄∙)
    → ST.∣ twoM₄ ∘∙ b ∣₂ ≡ ·π' 3 ST.∣ b ∣₂ ST.∣ b ∣₂
  two-composition₄ b = PT.rec (ST.squash₂ _ _)
    (λ { (a , p) → cong ST.∣_∣₂
      (cong (twoM₄ ∘∙_) (sym p) ∙ two-on-suspension 2 a ∙ cong₂ ∙Π p p) })
    (suspension-representative₄ b)

  -- A3 on classes, without choosing representatives.
  two-composition : (b : π' 6 M₄∙)
    → fst (π'∘∙Hom 5 twoM₄) b ≡ ·π' 5 b b
  two-composition = ST.elim (λ _ → ST.isSetPathImplicit) two-composition₆

  -- For A1 we apply the same Freudenthal/co-H calculation in degree 4.
  -- This avoids imposing a second, potentially different co-H structure
  -- on M₄ via a separately chosen naturality square for incl.
  two-restriction-null : PT.∥ twoM₄ ∘∙ incl∙ ≡ const∙ (S₊∙ 4) M₄∙ ∥₁
  two-restriction-null = Iso.fun ST.PathIdTrunc₀Iso
    (two-composition₄ incl∙ ∙ π₄M₄-double-zero ST.∣ incl∙ ∣₂)

-- Explicit cofibre universal property. A null restriction supplies a
-- map S⁵ → M₄; its meridians are the old cone paths closed by the nullity.
module Factor (F : M₄∙ →∙ M₄∙)
  (h : F ∘∙ incl∙ ≡ const∙ (S₊∙ 4) M₄∙) where
  factor-map : S₊∙ 5 →∙ M₄∙
  fst factor-map north = pt M₄∙
  fst factor-map south = pt M₄∙
  fst factor-map (merid a i) =
    (sym (snd F) ∙∙ cong (fst F) (push a) ∙∙ (λ j → fst (h j) (fst deg2∙ a))) i
  snd factor-map = refl

  underlying-factor : fst F ≡ fst (factor-map ∘∙ q∙)
  underlying-factor i (inl _) = snd F i
  underlying-factor i (inr b) = fst (h i) b
  underlying-factor i (push a j) = doubleCompPath-filler
    (sym (snd F)) (cong (fst F) (push a))
    (λ k → fst (h k) (fst deg2∙ a)) i j

  opaque
    factor-path : PT.∥ F ≡ factor-map ∘∙ q∙ ∥₁
    factor-path = Iso.fun ST.PathIdTrunc₀Iso
      (pointed-class-equal M1 F (factor-map ∘∙ q∙) underlying-factor)

opaque
  -- A1, in its stronger, actual-pointed-map form under mere existence.
  two-factors : PT.∥ Σ[ y ∈ (S₊∙ 5 →∙ M₄∙) ] twoM₄ ≡ y ∘∙ q∙ ∥₁
  two-factors = PT.rec PT.squash₁
    (λ h → PT.map (λ p → Factor.factor-map twoM₄ h , p) (Factor.factor-path twoM₄ h))
    two-restriction-null

-- A2: first the integral boundary is injective. It is enough that its
-- image contains the nonzero element 2 of π₄S⁴. The full identification
-- of its image with 2ℤ is not needed for this consequence of the paper.
opaque
  π₄S⁴-ℤ : GroupEquiv (π'Gr 3 (S₊∙ 4)) ℤGroup
  π₄S⁴-ℤ = GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 3)

boundary₅ : GroupHom (π'Gr 4 MooreCone.C) (π'Gr 3 (S₊∙ 4))
boundary₅ = MooreExact.boundary 3 (1 , refl)

opaque
  equiv-reflect-zero : {G H : Group₀} (e : GroupEquiv G H) (x : fst G)
    → fst (fst e) x ≡ GroupStr.1g (snd H) → x ≡ GroupStr.1g (snd G)
  equiv-reflect-zero e x p = sym (retEq (fst e) x)
    ∙ cong (invEq (fst e)) p ∙ IsGroupHom.pres1 (snd (invGroupEquiv e))

  π₅-cofib-incl-ℤ : PT.∥ GroupEquiv (π'Gr 4 MooreCone.C) ℤGroup ∥₁
  π₅-cofib-incl-ℤ = TR.rec {n = 1} PT.squash₁
    (λ p → PT.∣ compGroupEquiv (π'Iso 4 (isoToEquiv e , p))
      (GroupIso→GroupEquiv (πₙ'Sⁿ≅ℤ 4)) ∣₁)
    (isConnectedPath 1 (isConnectedSubtr 2 4 (sphereConnected 5))
      (Iso.fun e (pt MooreCone.C)) (ptSn 5) .fst)
    where
    e : Iso (typ MooreCone.C) (S₊ 5)
    e = Iso-cofibInr-Susp deg2∙

  boundary₅-nonzero : ((c : π' 5 MooreCone.C) → fst boundary₅ c ≡ 1π' 4) → Empty.⊥
  boundary₅-nonzero all-zero = PT.rec Empty.isProp⊥
    (λ { (c , p) → nonzero (sym p ∙ all-zero c) })
    (MooreExact.boundary-exact-A 3 (1 , refl) d .fst in-kernel)
    where
    a : π' 4 (S₊∙ 4)
    a = invEq (fst π₄S⁴-ℤ) (pos 1)
    d : π' 4 (S₊∙ 4)
    d = ·π' 3 a a
    in-kernel : fst (π'∘∙Hom 3 incl∙) d ≡ 1π' 4
    in-kernel = IsGroupHom.pres· (snd (π'∘∙Hom 3 incl∙)) a a
      ∙ π₄M₄-double-zero (fst (π'∘∙Hom 3 incl∙) a)
    degree-d : fst (fst π₄S⁴-ℤ) d ≡ pos 2
    degree-d = IsGroupHom.pres· (snd π₄S⁴-ℤ) a a
      ∙ cong₂ Int._+_ (secEq (fst π₄S⁴-ℤ) (pos 1)) (secEq (fst π₄S⁴-ℤ) (pos 1))
    nonzero : d ≡ 1π' 4 → Empty.⊥
    nonzero p = snotz (cong predℕ (Int.injPos
      (sym degree-d ∙ cong (fst (fst π₄S⁴-ℤ)) p ∙ IsGroupHom.pres1 (snd π₄S⁴-ℤ))))

-- Elementary integer fact used by the paper: a nonzero endomorphism of
-- ℤ is injective. Stating it for two groups equipped with integral
-- coordinates avoids any choice of a sign for the cofibre equivalence.
module IntegralKernel {C D : Group₀}
  (eC : GroupEquiv C ℤGroup) (eD : GroupEquiv D ℤGroup)
  (h : GroupHom C D)
  (nonzero : ((c : fst C) → fst h c ≡ GroupStr.1g (snd D)) → Empty.⊥) where
  private
    hℤ : GroupHom ℤGroup ℤGroup
    hℤ = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv eC))
      (compGroupHom h (GroupEquiv→GroupHom eD))
    k : ℤ
    k = fst hℤ (pos 1)
    coordinate : (c : fst C)
      → fst (fst eD) (fst h c) ≡ Int._·_ k (fst (fst eC) c)
    coordinate c = cong (fst (fst eD) ∘ fst h) (sym (retEq (fst eC) c))
      ∙ cong (λ f → fst f (fst (fst eC) c)) (characGroupHomℤ hℤ)
    k-nonzero : k ≡ pos 0 → Empty.⊥
    k-nonzero p = nonzero (λ c → equiv-reflect-zero eD (fst h c)
      (coordinate c ∙ cong (λ z → Int._·_ z (fst (fst eC) c)) p))
  opaque
    kernel-zero : (c : fst C) → fst h c ≡ GroupStr.1g (snd D)
      → c ≡ GroupStr.1g (snd C)
    kernel-zero c p = equiv-reflect-zero eC c
      (isIntegralℤ k (fst (fst eC) c)
        (sym (coordinate c) ∙ cong (fst (fst eD)) p ∙ IsGroupHom.pres1 (snd eD))
        k-nonzero)

opaque
  boundary₅-kernel-zero : (c : π' 5 MooreCone.C)
    → fst boundary₅ c ≡ 1π' 4 → c ≡ 1π' 5
  boundary₅-kernel-zero c p = PT.rec (ST.squash₂ _ _)
    (λ e → IntegralKernel.kernel-zero e π₄S⁴-ℤ boundary₅ boundary₅-nonzero c p)
    π₅-cofib-incl-ℤ

  π₅M₄-to-cofib-zero : (x : π' 5 M₄∙)
    → fst (π'∘∙Hom 4 MooreCone.j) x ≡ 1π' 5
  π₅M₄-to-cofib-zero x = boundary₅-kernel-zero _
    (MooreExact.boundary-exact-C 3 (1 , refl) _ .snd PT.∣ x , refl ∣₁)

  incl-π₅-surjective : isSurjective (π'∘∙Hom 4 incl∙)
  incl-π₅-surjective x = MooreExact.cofib-exact 4 (1 , refl) x .fst
    (π₅M₄-to-cofib-zero x)

-- The actual Hopf representatives; suspMap is the library's normalized
-- pointed suspension (suspMap-normalize compares it to suspFun∙).
η₄ : S₊∙ 5 →∙ S₊∙ 4
η₄ = suspMap 3 (suspMap 2 HopfMap)

η₅ : S₊∙ 6 →∙ S₊∙ 5
η₅ = suspMap 4 η₄

opaque
  π₅S⁴-Bool : GroupEquiv (π'Gr 4 (S₊∙ 4)) BoolGroup
  π₅S⁴-Bool = compGroupEquiv π₅S⁴≅ℤ/2 (GroupIso→GroupEquiv ℤGroup/2≅Bool)

  -- Freudenthal sends the Hopf generator of π₃S² onto generators in
  -- π₄S³ and π₅S⁴. Only surjectivity is required for generation.
  η₄-generates : (x : π' 5 (S₊∙ 4))
    → PT.∥ Σ[ k ∈ ℤ ] x ≡ (k ℤ[ π'Gr 4 (S₊∙ 4) ]· ST.∣ η₄ ∣₂) ∥₁
  η₄-generates x = PT.rec PT.squash₁ first (isSurjectiveSuspMap 1 x)
    where
    h : GroupHom (π'Gr 2 (S₊∙ 2)) (π'Gr 4 (S₊∙ 4))
    h = compGroupHom (suspMapπ'Hom 2) (suspMapπ'Hom 3)
    first : Σ[ a ∈ π' 4 (S₊∙ 3) ] (suspMapπ' 3 a ≡ x)
      → PT.∥ Σ[ k ∈ ℤ ] x ≡ (k ℤ[ π'Gr 4 (S₊∙ 4) ]· ST.∣ η₄ ∣₂) ∥₁
    first (a , p) = PT.map second (isSurjectiveSuspMap 0 a)
      where
      second : Σ[ b ∈ π' 3 (S₊∙ 2) ] (suspMapπ' 2 b ≡ a)
        → Σ[ k ∈ ℤ ] x ≡ (k ℤ[ π'Gr 4 (S₊∙ 4) ]· ST.∣ η₄ ∣₂)
      second (b , q) = fst gen ,
        sym p ∙ cong (suspMapπ' 3) (sym q)
        ∙ cong (fst h) (snd gen) ∙ homPresℤ· h ST.∣ HopfMap ∣₂ (fst gen)
        where
        gen : Σ[ k ∈ ℤ ] b ≡ (k ℤ[ π'Gr 2 (S₊∙ 2) ]· ST.∣ HopfMap ∣₂)
        gen = π₂S³-gen-by-HopfMap b

-- Every multiple of an element of a two-element group is 0 or that
-- element. This statement also handles the identity element correctly.
opaque
  Bool-cases : (b : Bool.Bool) → (b ≡ Bool.true) ⊎ (b ≡ Bool.false)
  Bool-cases Bool.true = inl refl
  Bool-cases Bool.false = inr refl

  Bool-powers : (b : Bool.Bool) (k : ℤ)
    → ((k ℤ[ BoolGroup ]· b) ≡ Bool.true) ⊎ ((k ℤ[ BoolGroup ]· b) ≡ b)
  Bool-powers Bool.true k = inl (rUnitℤ· BoolGroup k)
  Bool-powers Bool.false k = Bool-cases (k ℤ[ BoolGroup ]· Bool.false)

  two-element-powers : {G : Group₀} (e : GroupEquiv G BoolGroup)
    (x : fst G) (k : ℤ)
    → ((k ℤ[ G ]· x) ≡ GroupStr.1g (snd G)) ⊎ ((k ℤ[ G ]· x) ≡ x)
  two-element-powers {G} e x k with Bool-powers (fst (fst e) x) k
  ... | inl p = inl (equiv-reflect-zero e _
    (homPresℤ· (GroupEquiv→GroupHom e) x k ∙ p))
  ... | inr p = inr (sym (retEq (fst e) (k ℤ[ G ]· x))
    ∙ cong (invEq (fst e)) (homPresℤ· (GroupEquiv→GroupHom e) x k ∙ p)
    ∙ retEq (fst e) x)

  π₅S⁴-cases : (x : π' 5 (S₊∙ 4))
    → PT.∥ (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ η₄ ∣₂) ∥₁
  π₅S⁴-cases x = PT.rec PT.squash₁ cases (η₄-generates x)
    where
    cases : Σ[ k ∈ ℤ ] x ≡ (k ℤ[ π'Gr 4 (S₊∙ 4) ]· ST.∣ η₄ ∣₂)
      → PT.∥ (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ η₄ ∣₂) ∥₁
    cases (k , p) with two-element-powers π₅S⁴-Bool ST.∣ η₄ ∣₂ k
    ... | inl q = PT.∣ inl (p ∙ q) ∣₁
    ... | inr q = PT.∣ inr (p ∙ q) ∣₁

  -- A2. The alternative is merely asserted, as is the lift supplied by
  -- exactness; this is the truncation strength needed in the endgame.
  pi5M₄ : (x : π' 5 M₄∙)
    → PT.∥ (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ incl∙ ∘∙ η₄ ∣₂) ∥₁
  pi5M₄ x = PT.rec PT.squash₁ image-cases (incl-π₅-surjective x)
    where
    h : GroupHom (π'Gr 4 (S₊∙ 4)) (π'Gr 4 M₄∙)
    h = π'∘∙Hom 4 incl∙
    image-cases : Σ[ a ∈ π' 5 (S₊∙ 4) ] (fst h a ≡ x)
      → PT.∥ (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ incl∙ ∘∙ η₄ ∣₂) ∥₁
    image-cases (a , p) = PT.map convert (π₅S⁴-cases a)
      where
      convert : (a ≡ 1π' 5) ⊎ (a ≡ ST.∣ η₄ ∣₂)
        → (x ≡ 1π' 5) ⊎ (x ≡ ST.∣ incl∙ ∘∙ η₄ ∣₂)
      convert (inl q) = inl (sym p ∙ cong (fst h) q ∙ IsGroupHom.pres1 (snd h))
      convert (inr q) = inr (sym p ∙ cong (fst h) q)

TwoM₄NonNull : Type₀
TwoM₄NonNull = PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁ → Empty.⊥

opaque
  -- A1 + A2 and the supplied non-nullity hypothesis select the nonzero
  -- factor. Equality here is again equality of actual pointed maps.
  moore-identity : TwoM₄NonNull
    → PT.∥ twoM₄ ≡ (incl∙ ∘∙ η₄) ∘∙ q∙ ∥₁
  moore-identity twoM₄-nonnull = PT.rec PT.squash₁ select two-factors
    where
    select : Σ[ y ∈ (S₊∙ 5 →∙ M₄∙) ] (twoM₄ ≡ y ∘∙ q∙)
      → PT.∥ twoM₄ ≡ (incl∙ ∘∙ η₄) ∘∙ q∙ ∥₁
    select (y , p) = PT.rec PT.squash₁ select-case (pi5M₄ ST.∣ y ∣₂)
      where
      select-case : (ST.∣ y ∣₂ ≡ 1π' 5) ⊎ (ST.∣ y ∣₂ ≡ ST.∣ incl∙ ∘∙ η₄ ∣₂)
        → PT.∥ twoM₄ ≡ (incl∙ ∘∙ η₄) ∘∙ q∙ ∥₁
      select-case (inl r) = Empty.rec (twoM₄-nonnull
        (PT.map (λ s → p ∙ cong (_∘∙ q∙) s
            ∙ constantPointed≡ (const∙ (S₊∙ 5) M₄∙ ∘∙ q∙) refl)
          (Iso.fun ST.PathIdTrunc₀Iso r)))
      select-case (inr r) = PT.map (λ s → p ∙ cong (_∘∙ q∙) s)
        (Iso.fun ST.PathIdTrunc₀Iso r)

  postcompose-classes : (n : ℕ) {A B C : Pointed₀}
    (f : B →∙ C) (g : A →∙ B) (b : π' (suc n) A)
    → fst (π'∘∙Hom n (f ∘∙ g)) b
      ≡ fst (π'∘∙Hom n f) (fst (π'∘∙Hom n g) b)
  postcompose-classes n f g = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ b → cong ST.∣_∣₂ (∘∙-assoc f g b))

  -- A4. Equality under q is only assumed at the homotopy-class level;
  -- no coherent choice of representative or of a lift is required.
  double-lift : TwoM₄NonNull → (b : π' 6 M₄∙)
    → fst (π'∘∙Hom 5 q∙) b ≡ ST.∣ η₅ ∣₂
    → ·π' 5 b b ≡ ST.∣ incl∙ ∘∙ (η₄ ∘∙ η₅) ∣₂
  double-lift twoM₄-nonnull b qb = PT.rec (ST.squash₂ _ _)
    (λ p → sym (two-composition b)
      ∙ cong (λ f → fst (π'∘∙Hom 5 f) b) p
      ∙ postcompose-classes 5 (incl∙ ∘∙ η₄) q∙ b
      ∙ cong (fst (π'∘∙Hom 5 (incl∙ ∘∙ η₄))) qb
      ∙ cong ST.∣_∣₂ (∘∙-assoc incl∙ η₄ η₅))
    (moore-identity twoM₄-nonnull)
