{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.CoeffGen where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism hiding (retract)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Properties using (pre∘∙equiv)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Sigma
import Cubical.Data.Int as Int
import Cubical.Data.Sum as Sum
import Cubical.Data.Empty as Empty
open import Cubical.Data.Fin.Base using (Fin; fzero; fone; fzero≠fone)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Base hiding (group)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; homPresℤ·; ℤ·≡·)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Properties using (module AbGroupTheory; ℤ·isHom; multₗHom)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.CommRing using (CommRing; CommRing→AbGroup; makeCommRing)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.HITs.Sn using (S₊; S₊∙)
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp using (north; south; merid; ΩSuspAdjointIso)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.Homotopy.Group.Base using (IsoΩSphereMap)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as EMG
import Cubical.Cohomology.EilenbergMacLane.MayerVietoris as MayerVietoris
import Cubical.HITs.Truncation as TR
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Sphere.CoverPushout using (E; μ; E≃Pushout)
open import Sphere.K2Cohomology using (K₂; K2-odd)
import Sphere.CoverCohomology as Cover
open import Sphere.H5Norm public using (v; H5-E-ℤAb)
open import Sphere.Moore using
  (coeffMap; coeffHom; M4-pullback; integer-coefficient; integer-coefficient-one;
   sphereClass; sphere-coeff-equiv; sphere-coeff-map; sphereClass-natural)

private
  variable
    ℓ ℓ' ℓ'' ℓX : Level

-- Coefficient change is the postcomposition map from Moore, in every degree.
opaque
  coeff-comp : {A : AbGroup ℓ} {B : AbGroup ℓ'} {C : AbGroup ℓ''}
    {X : Type ℓX} (n : ℕ) (f : AbGroupHom A B) (g : AbGroupHom B C)
    (x : coHom n A X)
    → coeffMap n (compGroupHom f g) x ≡ coeffMap n g (coeffMap n f x)
  coeff-comp n f g = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    λ h → cong ST.∣_∣₂ (funExt λ a → inducedFun-EM-comp f g n (h a))

  coeff-id : (A : AbGroup ℓ) {X : Type ℓX} (n : ℕ) (x : coHom n A X)
    → coeffMap n (idGroupHom {G = AbGroup→Group A}) x ≡ x
  coeff-id A n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    λ h → cong ST.∣_∣₂ (funExt λ a → inducedFun-EM-id {G' = A} n (h a))

  coeff-retract : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (ι : AbGroupHom A B) (π : AbGroupHom B A)
    → ((a : fst A) → fst π (fst ι a) ≡ a)
    → {X : Type ℓX} (n : ℕ) (x : coHom n A X)
    → coeffMap n π (coeffMap n ι x) ≡ x
  coeff-retract {A = A} ι π r n x = sym (coeff-comp n ι π x)
    ∙ cong (λ (h : AbGroupHom A A) → coeffMap n h x)
        (GroupHom≡ {f = compGroupHom ι π} {g = idGroupHom} (funExt r))
    ∙ coeff-id A n x

  coeff-retract-injective : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (ι : AbGroupHom A B) (π : AbGroupHom B A)
    (r : (a : fst A) → fst π (fst ι a) ≡ a)
    {X : Type ℓX} (n : ℕ) (x y : coHom n A X)
    → coeffMap n ι x ≡ coeffMap n ι y → x ≡ y
  coeff-retract-injective ι π r n x y p = sym (coeff-retract ι π r n x)
    ∙ cong (coeffMap n π) p ∙ coeff-retract ι π r n y

-- The square-zero extension has exactly the prescribed multiplication.
module SquareZero (A : AbGroup ℓ) where
  private
    module A = AbGroupStr (snd A)
    module Z = AbGroupStr (snd ℤAbGroup)
    D = AbDirProd ℤAbGroup A
    module D = AbGroupStr (snd D)

  scale : Int.ℤ → fst A → fst A
  scale n a = n ℤ[ AbGroup→Group A ]· a

  opaque
    scale-mul : (n m : Int.ℤ) (a : fst A)
      → scale n (scale m a) ≡ scale (Int._·_ n m) a
    scale-mul n m a = sym (homPresℤ· (integer-coefficient A a) m n)
      ∙ cong (λ z → scale z a) (sym (ℤ·≡· n m))

    scale-add : (n : Int.ℤ) (a b : fst A)
      → scale n (A._+_ a b) ≡ A._+_ (scale n a) (scale n b)
    scale-add n = ℤ·isHom n A

    scale-sum : (n m : Int.ℤ) (a : fst A)
      → scale (Int._+_ n m) a ≡ A._+_ (scale n a) (scale m a)
    scale-sum n m a = distrℤ· (AbGroup→Group A) a n m

    scale-zero : (n : Int.ℤ) → scale n A.0g ≡ A.0g
    scale-zero n = IsGroupHom.pres1 (snd (multₗHom A n))

  mul : fst D → fst D → fst D
  mul (n , a) (m , b) = Int._·_ n m , A._+_ (scale n b) (scale m a)

  opaque
    mul-comm : (x y : fst D) → mul x y ≡ mul y x
    mul-comm (n , a) (m , b) = ΣPathP (Int.·Comm n m , A.+Comm (scale n b) (scale m a))

    mul-one : (x : fst D) → mul x (Int.pos 1 , A.0g) ≡ x
    mul-one (n , a) = ΣPathP (Int.·IdR n ,
      cong₂ A._+_ (scale-zero n) (integer-coefficient-one A a) ∙ A.+IdL a)

    mul-dist : (x y z : fst D) → mul x (D._+_ y z) ≡ D._+_ (mul x y) (mul x z)
    mul-dist (n , a) (m , b) (k , c) = ΣPathP (Int.·DistR+ n m k ,
      cong₂ A._+_ (scale-add n b c) (scale-sum m k a)
      ∙ AbGroupTheory.comm-4 A (scale n b) (scale n c) (scale m a) (scale k a))

    mul-assoc : (x y z : fst D) → mul x (mul y z) ≡ mul (mul x y) z
    mul-assoc (n , a) (m , b) (k , c) = ΣPathP (Int.·Assoc n m k ,
      cong (λ t → A._+_ t (scale (Int._·_ m k) a))
        (scale-add n (scale m c) (scale k b)
         ∙ cong₂ A._+_ (scale-mul n m c) (scale-mul n k b))
      ∙ sym (A.+Assoc (scale (Int._·_ n m) c) (scale (Int._·_ n k) b) (scale (Int._·_ m k) a))
      ∙ cong (A._+_ (scale (Int._·_ n m) c))
          (cong₂ A._+_
            (cong (λ t → scale t b) (Int.·Comm n k) ∙ sym (scale-mul k n b))
            (cong (λ t → scale t a) (Int.·Comm m k) ∙ sym (scale-mul k m a))
           ∙ sym (scale-add k (scale n b) (scale m a))))

  ring : CommRing ℓ
  ring = makeCommRing D.0g (Int.pos 1 , A.0g) D._+_ mul D.-_
    D.is-set D.+Assoc D.+IdR D.+InvR D.+Comm mul-assoc mul-one mul-dist mul-comm

  group : AbGroup ℓ
  group = CommRing→AbGroup ring

  ι : AbGroupHom A group
  fst ι a = Int.pos 0 , a
  snd ι = makeIsGroupHom (λ _ _ → refl)

  π : AbGroupHom group A
  fst π = snd
  snd π = makeIsGroupHom (λ _ _ → refl)

  retract : (a : fst A) → fst π (fst ι a) ≡ a
  retract a = refl

  opaque
    coHom-retract : {X : Type ℓX} (n : ℕ) (x : coHom n A X)
      → coeffMap n π (coeffMap n ι x) ≡ x
    coHom-retract = coeff-retract ι π retract

    coHom-injective : {X : Type ℓX} (n : ℕ) (x y : coHom n A X)
      → coeffMap n ι x ≡ coeffMap n ι y → x ≡ y
    coHom-injective = coeff-retract-injective ι π retract

opaque
  K2-H5-zero-group : (A : AbGroup ℓ) (x : coHom 5 A K₂) → x ≡ 0ₕ 5 {G = A}
  K2-H5-zero-group A x = SquareZero.coHom-injective A 5 x (0ₕ 5 {G = A})
    (K2-odd (SquareZero.ring A) 2 (coeffMap 5 (SquareZero.ι A) x)
     ∙ sym (IsGroupHom.pres1 (snd (coeffHom K₂ 5 (SquareZero.ι A)))))

  H6-E-tors-group : (A : AbGroup ℓ) (x : coHom 6 A E)
    → _+ₕ_ {n = 6} {G = A} x (_+ₕ_ {n = 6} {G = A} x x) ≡ 0ₕ 6 {G = A}
  H6-E-tors-group A x = SquareZero.coHom-injective A 6 _ (0ₕ 6 {G = A})
    (IsGroupHom.pres· (snd h) x (_+ₕ_ {n = 6} {G = A} x x)
     ∙ cong (_+ₕ_ {n = 6} {G = SquareZero.group A} (fst h x)) (IsGroupHom.pres· (snd h) x x)
     ∙ Cover.H6-E-tors (SquareZero.ring A) (fst h x)
     ∙ sym (IsGroupHom.pres1 (snd h)))
    where
    h : AbGroupHom (coHomGr 6 A E) (coHomGr 6 (SquareZero.group A) E)
    h = coeffHom E 6 (SquareZero.ι A)

-- Raw S² splitting.  Only EM loop equivalences and the suspension
-- adjunction are used; there is no multiplication on the coefficients.
private
  functions-pairIso : {Y : Type ℓX} {A : Type ℓ} {B : Type ℓ'}
    → Iso ((Y → A) × (Y → B)) (Y → A × B)
  Iso.fun functions-pairIso (f , g) y = f y , g y
  Iso.inv functions-pairIso f = (λ y → fst (f y)) , (λ y → snd (f y))
  Iso.sec functions-pairIso _ = refl
  Iso.ret functions-pairIso _ = refl

  swappedUncurryIso : {Y : Type ℓX} {A : Type ℓ}
    → Iso (Y → S₊ 2 → A) (S₊ 2 × Y → A)
  Iso.fun swappedUncurryIso f (s , y) = f y s
  Iso.inv swappedUncurryIso f y s = f (s , y)
  Iso.sec swappedUncurryIso _ = refl
  Iso.ret swappedUncurryIso _ = refl

  secondIsoAt : (A : AbGroup ℓ) (n : ℕ)
    → Iso (EM A (suc n)) (S₊∙ 2 →∙ EM∙ A (suc (suc (suc n))))
  secondIsoAt A n = compIso (Iso-EM-ΩEM+1 {G = A} (suc n))
    (compIso (IsoΩSphereMap {A = EM∙ A (suc (suc n))} 1)
      (compIso (pre∘∙equiv {A = S₊∙ 1}
        (EM≃ΩEM+1 {G = A} (suc (suc n)) , EM→ΩEM+1-0ₖ {G = A} (suc (suc n)))) ΩSuspAdjointIso))

  secondIso : (A : AbGroup ℓ) → Iso (EM A 2) (S₊∙ 2 →∙ EM∙ A 4)
  secondIso A = secondIsoAt A 1

  circleRaw : (A : AbGroup ℓ) (n : ℕ) → EM A (suc n) → S₊ 1 → EM A (suc (suc n))
  circleRaw A n w = fst (Iso.fun (IsoΩSphereMap {A = EM∙ A (suc (suc n))} 1)
    (EM→ΩEM+1 {G = A} (suc n) w))

  secondRawAt : (A : AbGroup ℓ) (n : ℕ) → EM A (suc n) → S₊ 2 → EM A (suc (suc (suc n)))
  secondRawAt A n w = fst (Iso.fun (secondIsoAt A n) w)

secondRaw : (A : AbGroup ℓ) → EM A 2 → S₊ 2 → EM A 4
secondRaw A = secondRawAt A 1

module GroupSplitting (A : AbGroup ℓ) (Y : Type ℓX) where
  private
    X = S₊ 2 × Y

  second : coHom 2 A Y → coHom 4 A X
  second = ST.map (λ w (s , y) → secondRaw A (w y) s)

  Ψ : coHom 4 A Y × coHom 2 A Y → coHom 4 A X
  Ψ (a , w) = _+ₕ_ {n = 4} {G = A} (coHomFun {G = A} 4 snd a) (second w)

  private
    rawIso : Iso ((Y → EM A 4) × (Y → EM A 2)) (X → EM A 4)
    rawIso = compIso Σ-swap-Iso
      (compIso functions-pairIso
        (compIso (codomainIso (prodIso (secondIso A) idIso))
          (compIso (codomainIso (invIso (EM→-charac {A = S₊∙ 2} {G = A} 4)))
            swappedUncurryIso)))

    carrierIso : Iso (coHom 4 A Y × coHom 2 A Y) (coHom 4 A X)
    carrierIso = compIso (invIso ST.setTruncOfProdIso) (ST.setTruncIso rawIso)

  opaque
    carrier-agrees : (p : coHom 4 A Y × coHom 2 A Y) → Iso.fun carrierIso p ≡ Ψ p
    carrier-agrees = ST.prodElim
      {A = Y → EM A 4} {B = Y → EM A 2}
      (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ a w → commₕ 4 {G = A} (second ST.∣ w ∣₂) (coHomFun {G = A} 4 snd ST.∣ a ∣₂))

    Ψ-isEquiv : isEquiv Ψ
    Ψ-isEquiv = subst isEquiv (funExt carrier-agrees) (isoToIsEquiv carrierIso)

  splitting : (coHom 4 A Y × coHom 2 A Y) ≃ coHom 4 A X
  splitting = Ψ , Ψ-isEquiv

private
  opaque
    circleRaw-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
      (φ : AbGroupHom A B) (n : ℕ) (w : EM A (suc n)) (a : S₊ 1)
      → inducedFun-EM φ (suc (suc n)) (circleRaw A n w a)
        ≡ circleRaw B n (inducedFun-EM φ (suc n) w) a
    circleRaw-natural φ n w base = refl
    circleRaw-natural {A = A} {B = B} φ n w (loop i) j =
      EMFun-EM→ΩEM+1 {G = A} {H = B} {ϕ = φ} (suc n) w (~ j) i

    secondRawAt-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
      (φ : AbGroupHom A B) (n : ℕ) (w : EM A (suc n)) (s : S₊ 2)
      → inducedFun-EM φ (suc (suc (suc n))) (secondRawAt A n w s)
        ≡ secondRawAt B n (inducedFun-EM φ (suc n) w) s
    secondRawAt-natural φ n w north = refl
    secondRawAt-natural φ n w south = refl
    secondRawAt-natural {A = A} {B = B} φ n w (merid a i) j =
      (sym (EMFun-EM→ΩEM+1 {G = A} {H = B} {ϕ = φ} (suc (suc n)) (circleRaw A n w a))
       ∙ cong (EM→ΩEM+1 {G = B} (suc (suc n))) (circleRaw-natural φ n w a)) j i

opaque
  secondRaw-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (φ : AbGroupHom A B) (w : EM A 2) (s : S₊ 2)
    → inducedFun-EM φ 4 (secondRaw A w s) ≡ secondRaw B (inducedFun-EM φ 2 w) s
  secondRaw-natural φ = secondRawAt-natural φ 1

  second-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'} (Y : Type ℓX)
    (φ : AbGroupHom A B) (w : coHom 2 A Y)
    → coeffMap 4 φ (GroupSplitting.second A Y w)
      ≡ GroupSplitting.second B Y (coeffMap 2 φ w)
  second-natural Y φ = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    λ w → cong ST.∣_∣₂ (funExt λ (s , y) → secondRaw-natural φ (w y) s)

-- Restriction along S² → K₂ is an equivalence for 2-truncated targets.
K2-res-group : (A : AbGroup ℓ) → coHom 2 A K₂ ≃ coHom 2 A (S₊ 2)
K2-res-group A = isoToEquiv (ST.setTruncIso
  (TR.univTrunc 4 {B = EM A 2 , hLevelEM A 2}))

K2-class : (A : AbGroup ℓ) → fst A → coHom 2 A K₂
K2-class A a = invEq (K2-res-group A) (sphereClass A 1 a)

opaque
  K2-class-isEquiv : (A : AbGroup ℓ) → isEquiv (K2-class A)
  K2-class-isEquiv A = snd (compEquiv
    (sphereClass A 1 , subst isEquiv (funExt (sphere-coeff-map A 1))
      (snd (fst (sphere-coeff-equiv A 1))))
    (invEquiv (K2-res-group A)))

  K2-class-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (φ : AbGroupHom A B) (a : fst A)
    → coeffMap 2 φ (K2-class A a) ≡ K2-class B (fst φ a)
  K2-class-natural {A = A} {B = B} φ a = Cover.equiv-injective (K2-res-group B)
    (sym (M4-pullback φ 2 TR.∣_∣ₕ (K2-class A a))
     ∙ cong (coeffMap 2 φ) (secEq (K2-res-group A) (sphereClass A 1 a))
     ∙ sphereClass-natural φ 1 a
     ∙ sym (secEq (K2-res-group B) (sphereClass B 1 (fst φ a))))

module GroupMV (A : AbGroup ℓ) where
  module V = MayerVietoris.MV A K₂ K₂ Cover.X snd μ
  module S = GroupSplitting A K₂

  opaque
    d-surjective : isSurjective (V.d 4)
    d-surjective x = V.Ker-i⊂Im-d 4 x
      (ΣPathP (K2-H5-zero-group A (fst (fst (V.i 5) x)) ,
               K2-H5-zero-group A (snd (fst (V.i 5) x))))

    Δ-convention : (n : ℕ) (a b : coHom n A K₂)
      → fst (V.Δ n) (a , b)
        ≡ _+ₕ_ {n = n} {G = A} (coHomFun {G = A} n snd a)
            (-ₕ_ {n = n} {G = A} (coHomFun {G = A} n μ b))
    Δ-convention n = ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ _ → refl)

    d-pr₂-zero : (n : ℕ) (a : coHom n A K₂)
      → fst (V.d n) (coHomFun {G = A} n snd a) ≡ 0ₕ (suc n) {G = A}
    d-pr₂-zero n a = V.Im-Δ⊂Ker-d n (coHomFun {G = A} n snd a)
      PT.∣ ((a , 0ₕ n {G = A}) ,
        (Δ-convention n a (0ₕ n {G = A})
         ∙ cong (_+ₕ_ {n = n} {G = A} (coHomFun {G = A} n snd a))
            (cong (-ₕ_ {n = n} {G = A}) (IsGroupHom.pres1 (snd (coHomHom {G = A} n μ)))
             ∙ cong ST.∣_∣₂ (funExt λ _ → EMG.-0ₖ {G = A} n))
         ∙ rUnitₕ n {G = A} (coHomFun {G = A} n snd a))) ∣₁

    d-first-zero : (a : coHom 4 A K₂) (w : coHom 2 A K₂)
      → fst (V.d 4) (S.Ψ (a , w)) ≡ fst (V.d 4) (S.second w)
    d-first-zero a w = IsGroupHom.pres· (snd (V.d 4)) (coHomFun {G = A} 4 snd a) (S.second w)
      ∙ cong (λ t → _+ₕ_ {n = 5} {G = A} t (fst (V.d 4) (S.second w))) (d-pr₂-zero 4 a)
      ∙ lUnitₕ 5 {G = A} (fst (V.d 4) (S.second w))

  representative : fst A → coHom 5 A Cover.Q
  representative a = fst (V.d 4) (S.second (K2-class A a))

  opaque
    representatives-surjective : (x : coHom 5 A Cover.Q)
      → PT.∥ Σ[ a ∈ fst A ] representative a ≡ x ∥₁
    representatives-surjective x = PT.map witness (d-surjective x)
      where
      witness : Σ[ y ∈ coHom 4 A Cover.X ] fst (V.d 4) y ≡ x
        → Σ[ a ∈ fst A ] representative a ≡ x
      witness (y , p) = a ,
        cong (λ w → fst (V.d 4) (S.second w))
          (secEq (K2-class A , K2-class-isEquiv A) (snd aw))
        ∙ sym (d-first-zero (fst aw) (snd aw))
        ∙ cong (fst (V.d 4)) (secEq S.splitting y) ∙ p
        where
        aw : coHom 4 A K₂ × coHom 2 A K₂
        aw = invEq S.splitting y
        a : fst A
        a = invEq (K2-class A , K2-class-isEquiv A) (snd aw)

-- Naturality of MV's boundary, at an abstract positive degree to prevent
-- the elaborator from unfolding high-dimensional EM path algebra.
opaque
  d-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (φ : AbGroupHom A B) (n : ℕ) (x : coHom (suc n) A Cover.X)
    → coeffMap (suc (suc n)) φ (fst (GroupMV.V.d A (suc n)) x)
      ≡ fst (GroupMV.V.d B (suc n)) (coeffMap (suc n) φ x)
  d-natural {A = A} {B = B} φ n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
    λ f → cong ST.∣_∣₂ (funExt λ
      { (inl _) → refl
      ; (inr _) → refl
      ; (push a i) j → EMFun-EM→ΩEM+1 {G = A} {H = B} {ϕ = φ} (suc n) (f a) (~ j) i })

  representative-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (φ : AbGroupHom A B) (a : fst A)
    → coeffMap 5 φ (GroupMV.representative A a) ≡ GroupMV.representative B (fst φ a)
  representative-natural {A = A} {B = B} φ a =
    d-natural φ 3 (GroupSplitting.second A K₂ (K2-class A a))
    ∙ cong (fst (GroupMV.V.d B 4))
      (second-natural K₂ φ (K2-class A a)
       ∙ cong (GroupSplitting.second B K₂) (K2-class-natural φ a))

-- Pullback along the already checked flattening equivalence.
Q-to-E-group : (A : AbGroup ℓ) (n : ℕ)
  → AbGroupEquiv (coHomGr n A Cover.Q) (coHomGr n A E)
Q-to-E-group A n = coHomEquiv {G = A} n (equivToIso E≃Pushout)

representative-E : (A : AbGroup ℓ) → fst A → coHom 5 A E
representative-E A a = fst (fst (Q-to-E-group A 5)) (GroupMV.representative A a)

opaque
  representatives-E-surjective : (A : AbGroup ℓ) (x : coHom 5 A E)
    → PT.∥ Σ[ a ∈ fst A ] representative-E A a ≡ x ∥₁
  representatives-E-surjective A x = PT.map
    (λ { (a , p) → a , cong (fst (fst (Q-to-E-group A 5))) p ∙ secEq (fst (Q-to-E-group A 5)) x })
    (GroupMV.representatives-surjective A (invEq (fst (Q-to-E-group A 5)) x))

  representative-E-natural : {A : AbGroup ℓ} {B : AbGroup ℓ'}
    (φ : AbGroupHom A B) (a : fst A)
    → coeffMap 5 φ (representative-E A a) ≡ representative-E B (fst φ a)
  representative-E-natural {A = A} {B = B} φ a =
    M4-pullback φ 5 (fst E≃Pushout) (GroupMV.representative A a)
    ∙ cong (fst (fst (Q-to-E-group B 5))) (representative-natural φ a)

  representative-E-coefficient : (A : AbGroup ℓ) (a : fst A)
    → coeffMap 5 (integer-coefficient A a) (representative-E ℤAbGroup (Int.pos 1))
      ≡ representative-E A a
  representative-E-coefficient A a = representative-E-natural (integer-coefficient A a) (Int.pos 1)
    ∙ cong (representative-E A) (integer-coefficient-one A a)

-- H⁵(E;ℤ) has precisely the zero class and the specified normalized v.
-- A surjective coefficient-natural family cannot have zero at 1: all
-- its integral values would then be zero. Thus its value at 1 is v.
opaque
  v-nonzero : v ≡ 0ₕ 5 {G = ℤAbGroup} → Empty.⊥
  v-nonzero p = fzero≠fone
    (sym (IsGroupHom.pres1 (snd H5-E-ℤAb))
     ∙ cong (fst (fst H5-E-ℤAb)) (sym p) ∙ secEq (fst H5-E-ℤAb) fone)

  integral-dichotomy : (x : coHom 5 ℤAbGroup E)
    → (x ≡ 0ₕ 5 {G = ℤAbGroup}) Sum.⊎ (x ≡ v)
  integral-dichotomy x = Sum.map
    (λ p → sym (retEq e x) ∙ p) (λ p → sym (retEq e x) ∙ p)
    (ℤ/2-elim {A = λ z → (invEq e z ≡ 0ₕ 5 {G = ℤAbGroup}) Sum.⊎ (invEq e z ≡ v)}
      (Sum.inl (sym (cong (invEq e) (IsGroupHom.pres1 (snd H5-E-ℤAb)))
        ∙ retEq e (0ₕ 5 {G = ℤAbGroup}))) (Sum.inr refl) (fst e x))
    where
    e : coHom 5 ℤAbGroup E ≃ Fin 2
    e = fst H5-E-ℤAb

  integral-representative-nonzero : representative-E ℤAbGroup (Int.pos 1) ≡ 0ₕ 5 {G = ℤAbGroup}
    → Empty.⊥
  integral-representative-nonzero p = PT.rec Empty.isProp⊥
    (λ { (a , q) → v-nonzero
      (sym q ∙ sym (representative-E-coefficient ℤAbGroup a)
       ∙ cong (coeffMap 5 (integer-coefficient ℤAbGroup a)) p
       ∙ IsGroupHom.pres1 (snd (coeffHom E 5 (integer-coefficient ℤAbGroup a)))) })
    (representatives-E-surjective ℤAbGroup v)

  integral-representative-is-v : representative-E ℤAbGroup (Int.pos 1) ≡ v
  integral-representative-is-v = Sum.rec
    (λ p → Empty.rec (integral-representative-nonzero p)) (λ p → p)
    (integral-dichotomy (representative-E ℤAbGroup (Int.pos 1)))

  coeff-gen-E : (A : AbGroup ℓ) (x : coHom 5 A E)
    → PT.∥ Σ[ φ ∈ AbGroupHom ℤAbGroup A ] coeffMap 5 φ v ≡ x ∥₁
  coeff-gen-E A x = PT.map
    (λ { (a , p) → integer-coefficient A a ,
      cong (coeffMap 5 (integer-coefficient A a)) (sym integral-representative-is-v)
      ∙ representative-E-coefficient A a ∙ p })
    (representatives-E-surjective A x)
