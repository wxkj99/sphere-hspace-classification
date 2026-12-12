{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.CoverCohomology where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function using (_∘_)
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws using
  (cong-∙; symDistr; rUnit; lCancel; rCancel)
open import Cubical.Functions.Morphism using (module morphLemmas)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism hiding (section)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; isSetℕ; module PlusBis)
open PlusBis using (_+'_; +'-comm; +'-assoc)
import Cubical.Data.Sum as Sum
open import Cubical.Data.Unit using (tt)
import Cubical.Data.Bool as Bool
import Cubical.Data.Empty as Empty
import Cubical.Data.Int as Int
import Cubical.Data.Int.IsEven as IntEven
open import Cubical.Algebra.CommRing.Instances.Int using (ℤCommRing)
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (Bool≅ℤGroup/2)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤAbGroup/_)
open import Cubical.Data.Sigma
open import Cubical.HITs.Sn using (S₊; S₊∙; ptSn)
open import Cubical.HITs.Susp using (north; south; merid; toSusp)
open import Cubical.Homotopy.EilenbergMacLane.Properties using
  (ΩEM+1→EM-gen; ΩEM+1→EM-gen-hom; ΩEM+1→EM-gen-refl)
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using
  (Hⁿ[Sⁿ,G]≅Hⁿ⁺¹[Sⁿ⁺¹,G]; HⁿSⁿ↓; HⁿSⁿ-raw≃G-inv-isInv;
   HⁿSⁿ-raw≃G-inv)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as EMCup
open import Cubical.HITs.Pushout.Base
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Ring.Properties using (module RingTheory)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.DirectProduct using (AbDirProd)
open import Cubical.Algebra.CommRing using
  (CommRing; CommRingStr; CommRing→AbGroup; CommRing→Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as EMG
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.CupProduct
import Cubical.Cohomology.EilenbergMacLane.MayerVietoris as MayerVietoris
import Cubical.ZCohomology.GroupStructure as Z
open import Sphere.CoverPushout using (E; μ; E≃Pushout)
open import Sphere.K2Cohomology using
  (K₂; k₂; ι; eK₂; K2-odd; K2-constants; cup-e-equiv; positive-constant; K2-res-equiv)
import Sphere.S2Product as Product

X : Type₀
X = S₊ 2 × K₂

Q : Type₀
Q = Pushout {A = X} snd μ

section : K₂ → X
section y = ptSn 2 , y

sphere-section : S₊ 2 → X
sphere-section s = s , k₂

opaque
  μ-section : (y : K₂) → μ (section y) ≡ y
  μ-section y = cong (λ t → Z._+ₖ_ {n = 2} t y) (Z.-0ₖ {n = 2})
    ∙ Z.lUnitₖ 2 y

  μ-sphere-section : (s : S₊ 2) → μ (sphere-section s) ≡ Z.-ₖ_ {n = 2} (ι s)
  μ-sphere-section s = Z.rUnitₖ 2 (Z.-ₖ_ {n = 2} (ι s))

private
  variable
    ℓ ℓA ℓB ℓC : Level

-- These lemmas keep degree and coefficient parameters abstract. In
-- particular, none asks unification to recover an index from an EM type.
opaque
  pull-comp : {G : AbGroup ℓ} {A : Type ℓA} {B : Type ℓB} {C : Type ℓC}
    (n : ℕ) (f : A → B) (g : B → C) (x : coHom n G C)
    → coHomFun {G = G} n f (coHomFun {G = G} n g x)
      ≡ coHomFun {G = G} n (g ∘ f) x
  pull-comp {G = G} n f g =
    ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

  pull-id : {G : AbGroup ℓ} {A : Type ℓA} (n : ℕ) (x : coHom n G A)
    → coHomFun {G = G} n (λ x → x) x ≡ x
  pull-id n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

  nat-transport-loop : (B : ℕ → Type ℓB) (n : ℕ) (p : n ≡ n) (x : B n)
    → subst B p x ≡ x
  nat-transport-loop B n p x = cong (λ q → subst B q x) (isSetℕ n n p refl)
    ∙ transportRefl x

  pull-cup : (R : CommRing ℓ) {A : Type ℓA} {B : Type ℓB}
    (n m : ℕ) (f : A → B)
    (x : coHom n (CommRing→AbGroup R) B) (y : coHom m (CommRing→AbGroup R) B)
    → coHomFun {G = CommRing→AbGroup R} (n +' m) f
        (_⌣_ {G'' = CommRing→Ring R} {n = n} {m = m} x y)
      ≡ _⌣_ {G'' = CommRing→Ring R} {n = n} {m = m}
        (coHomFun {G = CommRing→AbGroup R} n f x)
        (coHomFun {G = CommRing→AbGroup R} m f y)
  pull-cup R n m f =
    ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ _ → refl)

-- The sphere reflection used in the definition of the integral K₂ inverse.
sphere-minus : S₊ 2 → S₊ 2
sphere-minus north = north
sphere-minus south = north
sphere-minus (merid a i) = (merid (ptSn 1) ∙ sym (merid a)) i

opaque
  ι-minus : (s : S₊ 2) → Z.-ₖ_ {n = 2} (ι s) ≡ ι (sphere-minus s)
  ι-minus north = refl
  ι-minus south = refl
  ι-minus (merid a i) = refl

  sphere-minus-loop : (a : S₊ 1)
    → cong sphere-minus (toSusp (S₊∙ 1) a) ≡ sym (toSusp (S₊∙ 1) a)
  sphere-minus-loop a =
    cong-∙ sphere-minus (merid a) (sym (merid (ptSn 1)))
    ∙ cong ((merid (ptSn 1) ∙ sym (merid a)) ∙_)
        (cong sym (rCancel (merid (ptSn 1))))
    ∙ sym (rUnit (merid (ptSn 1) ∙ sym (merid a)))
    ∙ sym (symDistr (merid a) (sym (merid (ptSn 1))))

  Ω-gen-minus : (G : AbGroup ℓ) (n : ℕ) (x : EM G (suc n)) (p : x ≡ x)
    → ΩEM+1→EM-gen {G = G} n x (sym p)
      ≡ EMG.-ₖ_ {G = G} {n = n} (ΩEM+1→EM-gen {G = G} n x p)
  Ω-gen-minus G n x = morphLemmas.distrMinus _∙_ (EMG._+ₖ_ {G = G} {n = n})
    (ΩEM+1→EM-gen {G = G} n x) (ΩEM+1→EM-gen-hom {G = G} n x)
    refl (0ₖ {G = G} n) sym (EMG.-ₖ_ {G = G} {n = n})
    (EMG.lUnitₖ n) (EMG.rUnitₖ n) lCancel (EMG.rCancelₖ n)
    (EMG.assocₖ n) (ΩEM+1→EM-gen-refl {G = G} n x)

  equiv-injective : {A : Type ℓA} {B : Type ℓB} (e : A ≃ B)
    {x y : A} → fst e x ≡ fst e y → x ≡ y
  equiv-injective e {x} {y} p = sym (retEq e x) ∙ cong (invEq e) p ∙ retEq e y

  sphere-minus-pull : (G : AbGroup ℓ) (x : coHom 2 G (S₊ 2))
    → coHomFun {G = G} 2 sphere-minus x ≡ -ₕ_ {n = 2} {G = G} x
  sphere-minus-pull G x = equiv-injective (fst down)
    (calc x ∙ sym (IsGroupHom.presinv (snd down) x))
    where
    down : AbGroupEquiv (coHomGr 2 G (S₊ 2)) (coHomGr 1 G (S₊ 1))
    down = invGroupEquiv (Hⁿ[Sⁿ,G]≅Hⁿ⁺¹[Sⁿ⁺¹,G] G 0)

    calc : (x : coHom 2 G (S₊ 2))
      → HⁿSⁿ↓ G 0 (coHomFun {G = G} 2 sphere-minus x)
        ≡ -ₕ_ {n = 1} {G = G} (HⁿSⁿ↓ G 0 x)
    calc = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      cong ST.∣_∣₂ (funExt λ a →
        cong (ΩEM+1→EM-gen {G = G} 1 (f north))
          (cong (cong f) (sphere-minus-loop a))
        ∙ Ω-gen-minus G 1 (f north) (cong f (toSusp (S₊∙ 1) a)))

module Cohomology {ℓ : Level} (R : CommRing ℓ) where
  G : AbGroup ℓ
  G = CommRing→AbGroup R

  H : ℕ → Type₀ → Type ℓ
  H n A = coHom n G A

  HG : ℕ → Type₀ → AbGroup ℓ
  HG n A = coHomGr n G A

  add : {A : Type₀} (n : ℕ) → H n A → H n A → H n A
  add n = _+ₕ_ {n = n} {G = G}

  neg : {A : Type₀} (n : ℕ) → H n A → H n A
  neg n = -ₕ_ {n = n} {G = G}

  z : {A : Type₀} (n : ℕ) → H n A
  z n = 0ₕ n {G = G}

  pull : {A B : Type₀} (n : ℕ) → (A → B) → H n B → H n A
  pull n = coHomFun {G = G} n

  module MV = MayerVietoris.MV G K₂ K₂ X snd μ
  module S² = Product.Generic R K₂ 2

  -- Native cup degrees avoid non-definitional transports at 2,4,6.
  Ψ : (m : ℕ) → H (2 +' m) K₂ × H m K₂ → H (2 +' m) X
  Ψ m = S².Positive.Ψ m

  Ψ-equiv : (m : ℕ) → AbGroupEquiv
    (AbDirProd (HG (2 +' m) K₂) (HG m K₂)) (HG (2 +' m) X)
  Ψ-equiv m = S².Positive.sphereProductGroupEquiv m

  -- This is exactly the library convention: left pullback minus right.
  Δ-convention : (n : ℕ) (a b : H n K₂)
    → fst (MV.Δ n) (a , b) ≡ add n (pull n snd a) (neg n (pull n μ b))
  Δ-convention n = ST.elim2
    (λ _ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ _ → refl)

  opaque
    pull-section-pr₂ : (n : ℕ) (a : H n K₂)
      → pull n section (pull n snd a) ≡ a
    pull-section-pr₂ n a = pull-comp n section snd a ∙ pull-id n a

    pull-section-μ : (n : ℕ) (a : H n K₂)
      → pull n section (pull n μ a) ≡ a
    pull-section-μ n a = pull-comp n section μ a
      ∙ cong (λ f → pull n f a) (funExt μ-section) ∙ pull-id n a

    sphere-generator-at-section : pull 2 section S².γ ≡ z 2
    sphere-generator-at-section = refl

    Ψ-section : (m : ℕ) (a : H (2 +' m) K₂) (w : H m K₂)
      → pull (2 +' m) section (Ψ m (a , w)) ≡ a
    Ψ-section m a w =
      IsGroupHom.pres· (snd (coHomHom {G = G} (2 +' m) section)) _ _
      ∙ cong₂ (add (2 +' m)) (pull-section-pr₂ (2 +' m) a)
          (pull-cup R 2 m section S².γ (S².pr₂* m w)
           ∙ cong₂ (_⌣_ {G'' = CommRing→Ring R} {n = 2} {m = m})
               sphere-generator-at-section (pull-section-pr₂ m w)
           ∙ 0ₕ-⌣ {G'' = CommRing→Ring R} 2 m w)
      ∙ rUnitₕ (2 +' m) {G = G} a

    Ψ-first : (m : ℕ) (a : H (2 +' m) K₂)
      → Ψ m (a , z m) ≡ pull (2 +' m) snd a
    Ψ-first m a = cong (add (2 +' m) (pull (2 +' m) snd a))
      (cong (_⌣_ {G'' = CommRing→Ring R} {n = 2} {m = m} S².γ)
        (IsGroupHom.pres1 (snd (coHomHom {G = G} m snd)))
       ∙ ⌣-0ₕ {G'' = CommRing→Ring R} 2 m S².γ)
      ∙ rUnitₕ (2 +' m) {G = G} (pull (2 +' m) snd a)

    X-H⁵-zero : (x : H 5 X) → x ≡ z 5
    X-H⁵-zero x = sym (secEq (fst (Ψ-equiv 3)) x)
      ∙ cong (Ψ 3) (ΣPathP (K2-odd R 2 (fst pre) , K2-odd R 1 (snd pre)))
      ∙ IsGroupHom.pres1 (snd (Ψ-equiv 3))
      where
      pre : H 5 K₂ × H 3 K₂
      pre = invEq (fst (Ψ-equiv 3)) x

    H5-d-surjective : isSurjective (MV.d 4)
    H5-d-surjective x = MV.Ker-i⊂Im-d 4 x
      (ΣPathP (K2-odd R 2 (fst (fst (MV.i 5) x))
             , K2-odd R 2 (snd (fst (MV.i 5) x))))

    H6-i-kernel-zero : isInjective (MV.i 6)
    H6-i-kernel-zero x p = PT.rec (ST.squash₂ _ _)
      (λ { (y , q) → sym q ∙ cong (fst (MV.d 5)) (X-H⁵-zero y)
        ∙ IsGroupHom.pres1 (snd (MV.d 5)) })
      (MV.Ker-i⊂Im-d 5 x p)

    H6-i-injective : isMono (MV.i 6)
    H6-i-injective = isInjective→isMono (MV.i 6) H6-i-kernel-zero

    d-pr₂-zero : (n : ℕ) (a : H n K₂)
      → fst (MV.d n) (pull n snd a) ≡ z (suc n)
    d-pr₂-zero n a = MV.Im-Δ⊂Ker-d n (pull n snd a)
      PT.∣ ((a , z n) ,
        (Δ-convention n a (z n) ∙ cong (add n (pull n snd a))
          (cong (neg n) (IsGroupHom.pres1 (snd (coHomHom {G = G} n μ)))
           ∙ cong ST.∣_∣₂ (funExt λ _ → EMG.-0ₖ {G = G} n))
         ∙ rUnitₕ n {G = G} (pull n snd a))) ∣₁

    d4-Ψ-first-zero : (a : H 4 K₂) (w : H 2 K₂)
      → fst (MV.d 4) (Ψ 2 (a , w)) ≡ fst (MV.d 4) (Ψ 2 (z 4 , w))
    d4-Ψ-first-zero a w =
      IsGroupHom.pres· (snd (MV.d 4)) (pull 4 snd a) (S².cupCoefficient 2 w)
      ∙ cong (λ t → add 5 t (fst (MV.d 4) (S².cupCoefficient 2 w))) (d-pr₂-zero 4 a)
      ∙ lUnitₕ 5 {G = G} (fst (MV.d 4) (S².cupCoefficient 2 w))
      ∙ cong (fst (MV.d 4)) (sym (lUnitₕ 4 {G = G} (S².cupCoefficient 2 w)))

  -- The first general-R assertion does not require the binomial calculation.
  scalar-e : fst R → H 2 K₂
  scalar-e r = fst (fst (cup-e-equiv R 0)) (fst (fst (K2-constants R)) r)

  scalar-e-equiv : AbGroupEquiv G (HG 2 K₂)
  scalar-e-equiv = compGroupEquiv (K2-constants R) (cup-e-equiv R 0)

  opaque
    H5-R : (x : H 5 Q)
      → PT.∥ Σ[ r ∈ fst R ] fst (MV.d 4) (Ψ 2 (z 4 , scalar-e r)) ≡ x ∥₁
    H5-R x = PT.map representative (H5-d-surjective x)
      where
      representative : Σ[ y ∈ H 4 X ] fst (MV.d 4) y ≡ x
        → Σ[ r ∈ fst R ] fst (MV.d 4) (Ψ 2 (z 4 , scalar-e r)) ≡ x
      representative (y , p) = r ,
        (cong (λ w → fst (MV.d 4) (Ψ 2 (z 4 , w)))
          (secEq (fst scalar-e-equiv) (snd aw))
         ∙ sym (d4-Ψ-first-zero (fst aw) (snd aw))
         ∙ cong (fst (MV.d 4)) (secEq (fst (Ψ-equiv 2)) y) ∙ p)
        where
        aw : H 4 K₂ × H 2 K₂
        aw = invEq (fst (Ψ-equiv 2)) y
        r : fst R
        r = invEq (fst scalar-e-equiv) (snd aw)

  opaque
    -- Contravariant: pullback along E ≃ Q gives H(Q) ≃ H(E).
    Q-to-E : (n : ℕ) → AbGroupEquiv (HG n Q) (HG n E)
    Q-to-E n = coHomEquiv {G = G} n (equivToIso E≃Pushout)

    H5-E-representatives : (x : H 5 E)
      → PT.∥ Σ[ r ∈ fst R ]
          fst (fst (Q-to-E 5)) (fst (MV.d 4) (Ψ 2 (z 4 , scalar-e r))) ≡ x ∥₁
    H5-E-representatives x = PT.map
      (λ { (r , p) → r , cong (fst (fst (Q-to-E 5))) p ∙ secEq (fst (Q-to-E 5)) x })
      (H5-R (invEq (fst (Q-to-E 5)) x))

  e : H 2 K₂
  e = eK₂ R

  constant : {A : Type₀} → fst R → H 0 A
  constant r = ST.∣ (λ _ → r) ∣₂

  sphereCoeff-equiv : AbGroupEquiv (HG 2 (S₊ 2)) G
  sphereCoeff-equiv = Product.sphereCoefficientEquiv R K₂

  sphereCoeff : H 2 (S₊ 2) → fst R
  sphereCoeff = fst (fst sphereCoeff-equiv)

  sphereScalar : fst R → H 2 (S₊ 2)
  sphereScalar r = _⌣_ {G'' = CommRing→Ring R} {n = 2} {m = 0} S².s (constant r)

  u : fst R
  u = sphereCoeff (pull 2 ι e)

  e-coordinates : H 2 K₂ × H 0 K₂
  e-coordinates = invEq (fst (Ψ-equiv 0)) (pull 2 μ e)

  c : fst R
  c = invEq (fst (K2-constants R)) (snd e-coordinates)

  opaque
    sphereScalar-coeff : (r : fst R) → sphereCoeff (sphereScalar r) ≡ r
    sphereScalar-coeff r =
      sym (cong sphereCoeff (cong ST.∣_∣₂ (funExt λ s →
        nat-transport-loop (EM G) 2 (+'-comm 2 0)
          (EMCup._⌣ₖ_ {G'' = CommRing→Ring R} {n = 2} {m = 0} (fst S².s-raw s) r))))
      ∙ HⁿSⁿ-raw≃G-inv-isInv (CommRing→Ring R) 2 r

    e-coordinate-first : fst e-coordinates ≡ e
    e-coordinate-first = sym (Ψ-section 0 (fst e-coordinates) (snd e-coordinates))
      ∙ cong (pull 2 section) (secEq (fst (Ψ-equiv 0)) (pull 2 μ e))
      ∙ pull-section-μ 2 e

    μ-e-decomposition : pull 2 μ e ≡ Ψ 0 (e , constant c)
    μ-e-decomposition = sym (secEq (fst (Ψ-equiv 0)) (pull 2 μ e))
      ∙ cong (Ψ 0) (ΣPathP (e-coordinate-first , sym (secEq (fst (K2-constants R)) (snd e-coordinates))))

    pull-sphere-pr₂-positive : (n : ℕ) (a : H (suc n) K₂)
      → pull (suc n) sphere-section (pull (suc n) snd a) ≡ z (suc n)
    pull-sphere-pr₂-positive n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      λ f → positive-constant G n (f k₂)

    Ψ-sphere : (a : H 2 K₂) (r : fst R)
      → pull 2 sphere-section (Ψ 0 (a , constant r)) ≡ sphereScalar r
    Ψ-sphere a r =
      IsGroupHom.pres· (snd (coHomHom {G = G} 2 sphere-section)) _ _
      ∙ cong₂ (add 2) (pull-sphere-pr₂-positive 1 a)
          (pull-cup R 2 0 sphere-section S².γ (constant r)
           ∙ cong (λ t → _⌣_ {G'' = CommRing→Ring R} {n = 2} {m = 0} t (constant r))
               (pull-comp 2 sphere-section fst S².s ∙ pull-id 2 S².s))
      ∙ lUnitₕ 2 {G = G} (sphereScalar r)

    μ-e-sphere : pull 2 sphere-section (pull 2 μ e) ≡ neg 2 (pull 2 ι e)
    μ-e-sphere = pull-comp 2 sphere-section μ e
      ∙ cong (λ f → pull 2 f e) (funExt λ s → μ-sphere-section s ∙ ι-minus s)
      ∙ sym (pull-comp 2 sphere-minus ι e)
      ∙ sphere-minus-pull G (pull 2 ι e)

    c-is-minus-u : c ≡ AbGroupStr.-_ (snd G) u
    c-is-minus-u = sym (sphereScalar-coeff c)
      ∙ cong sphereCoeff
          (sym (Ψ-sphere e c)
           ∙ cong (pull 2 sphere-section) (sym μ-e-decomposition)
           ∙ μ-e-sphere)
      ∙ IsGroupHom.presinv (snd sphereCoeff-equiv) (pull 2 ι e)

  mulR : fst R → fst R → fst R
  mulR = CommRingStr._·_ (snd R)

  one : fst R
  one = CommRingStr.1r (snd R)

  cup : {A : Type₀} (n m : ℕ) → H n A → H m A → H (n +' m) A
  cup n m = _⌣_ {G'' = CommRing→Ring R} {n = n} {m = m}

  opaque
    scalar-cup-comm : {A : Type₀} (x : H 2 A) (r : fst R)
      → cup 2 0 x (constant r) ≡ cup 0 2 (constant r) x
    scalar-cup-comm {A} x r = comm⌣ {G'' = R} 2 0 x (constant r)
      ∙ nat-transport-loop (λ n → H n A) 2 (+'-comm 0 2)
          (-ₕ^[_·_] {G' = G} 2 0 {k = 2} (cup 0 2 (constant r) x))
      ∙ -ₕ^[_·_]-even {G' = G} 2 0 {k = 2} (Sum.inl tt) (cup 0 2 (constant r) x)

    sphereScalar-mul : (r t : fst R)
      → cup 2 0 (sphereScalar r) (constant t) ≡ sphereScalar (mulR r t)
    sphereScalar-mul r t = assoc⌣ {G'' = CommRing→Ring R} 2 0 0 S².s (constant r) (constant t)
      ∙ nat-transport-loop (λ n → H n (S₊ 2)) 2 (+'-assoc 2 0 0)
          (sphereScalar (mulR r t))

    e-restriction-scalar : sphereScalar u ≡ pull 2 ι e
    e-restriction-scalar = equiv-injective (fst sphereCoeff-equiv) (sphereScalar-coeff u)

    restriction-scalars-equiv : AbGroupEquiv G (HG 2 (S₊ 2))
    restriction-scalars-equiv = compGroupEquiv scalar-e-equiv (K2-res-equiv R)

    restriction-scalars-β : (r : fst R)
      → fst (fst restriction-scalars-equiv) r ≡ pull 2 ι (scalar-e r)
    restriction-scalars-β r = refl

  v : fst R
  v = invEq (fst restriction-scalars-equiv) S².s

  opaque
    u-is-unit : mulR u v ≡ one
    u-is-unit = sym (sphereScalar-coeff (mulR u v))
      ∙ cong sphereCoeff
          (sym (sphereScalar-mul u v)
           ∙ cong (λ x → cup 2 0 x (constant v)) e-restriction-scalar
           ∙ scalar-cup-comm (pull 2 ι e) v
           ∙ sym (pull-cup R 0 2 ι (constant v) e)
           ∙ sym (restriction-scalars-β v)
           ∙ secEq (fst restriction-scalars-equiv) S².s)
      ∙ Product.s↦1 R K₂

  scale : {A : Type₀} (n : ℕ) → fst R → H n A → H n A
  scale n r x = cup 0 n (constant r) x

  opaque
    c-is-unit : mulR c (AbGroupStr.-_ (snd G) v) ≡ one
    c-is-unit = cong (λ r → mulR r (AbGroupStr.-_ (snd G) v)) c-is-minus-u
      ∙ RingTheory.-DistL· (CommRing→Ring R) u (AbGroupStr.-_ (snd G) v)
      ∙ cong (AbGroupStr.-_ (snd G)) (RingTheory.-DistR· (CommRing→Ring R) u v)
      ∙ GroupTheory.invInv (AbGroup→Group G) (mulR u v)
      ∙ u-is-unit

    scale-mul : {A : Type₀} (n : ℕ) (r t : fst R) (x : H n A)
      → scale n r (scale n t x) ≡ scale n (mulR r t) x
    scale-mul {A} n r t x = sym
      (assoc⌣ {G'' = CommRing→Ring R} 0 0 n (constant r) (constant t) x
       ∙ nat-transport-loop (λ j → H j A) n (+'-assoc 0 0 n) (scale n r (scale n t x)))

    scale-one : {A : Type₀} (n : ℕ) (x : H n A) → scale n one x ≡ x
    scale-one n = 1ₕ-⌣ {G'' = CommRing→Ring R} n

    scale-add : {A : Type₀} (n : ℕ) (r : fst R) (x y : H n A)
      → scale n r (add n x y) ≡ add n (scale n r x) (scale n r y)
    scale-add n r = distrL⌣ {G'' = CommRing→Ring R} 0 n (constant r)

    scale-zero : {A : Type₀} (n : ℕ) (r : fst R) → scale {A = A} n r (z n) ≡ z n
    scale-zero {A} n r = ⌣-0ₕ {G'' = CommRing→Ring R} {A = A} 0 n (constant r)

    scale-product-left : {A : Type₀} (n m : ℕ) (r : fst R) (x : H n A) (y : H m A)
      → cup n m (scale n r x) y ≡ scale (n +' m) r (cup n m x y)
    scale-product-left {A} n m r x y =
      assoc⌣ {G'' = CommRing→Ring R} 0 n m (constant r) x y
      ∙ nat-transport-loop (λ j → H j A) (n +' m) (+'-assoc 0 n m)
          (scale (n +' m) r (cup n m x y))

    scalar-central : {A : Type₀} (n : ℕ) (x : H (suc n) A) (r : fst R)
      → cup (suc n) 0 x (constant r) ≡ scale (suc n) r x
    scalar-central {A} n x r = comm⌣ {G'' = R} (suc n) 0 x (constant r)
      ∙ nat-transport-loop (λ j → H j A) (suc n) (+'-comm 0 (suc n))
          (-ₕ^[_·_] {G' = G} (suc n) 0 {k = suc n} (scale (suc n) r x))
      ∙ -ₕ^[_·_]-even {G' = G} (suc n) 0 {k = suc n} (Sum.inr tt) (scale (suc n) r x)

    scale-product-right : {A : Type₀} (n m : ℕ) (r : fst R) (x : H (suc n) A) (y : H m A)
      → cup (suc n) m x (scale m r y) ≡ scale ((suc n) +' m) r (cup (suc n) m x y)
    scale-product-right {A} n m r x y =
      sym (assoc⌣ {G'' = CommRing→Ring R} (suc n) 0 m x (constant r) y
        ∙ nat-transport-loop (λ j → H j A) ((suc n) +' m) (+'-assoc (suc n) 0 m)
            (cup (suc n) m x (scale m r y)))
      ∙ cong (λ t → cup (suc n) m t y) (scalar-central n x r)
      ∙ scale-product-left (suc n) m r x y

    Ψ-scale : (m : ℕ) (r : fst R) (a : H (2 +' m) K₂) (w : H m K₂)
      → scale (2 +' m) r (Ψ m (a , w))
        ≡ Ψ m (scale (2 +' m) r a , scale m r w)
    Ψ-scale m r a w = scale-add (2 +' m) r (pull (2 +' m) snd a) (S².cupCoefficient m w)
      ∙ cong₂ (add (2 +' m)) (sym (pull-cup R 0 (2 +' m) snd (constant r) a))
          (sym (scale-product-right 1 m r S².γ (pull m snd w))
           ∙ cong (cup 2 m S².γ) (sym (pull-cup R 0 m snd (constant r) w)))

    scale-c-injective : {A : Type₀} (n : ℕ) {x y : H n A}
      → scale n c x ≡ scale n c y → x ≡ y
    scale-c-injective {A} n {x} {y} p = sym (undo x)
      ∙ cong (scale n (AbGroupStr.-_ (snd G) v)) p ∙ undo y
      where
      undo : (x : H n A) → scale n (AbGroupStr.-_ (snd G) v) (scale n c x) ≡ x
      undo x = scale-mul n (AbGroupStr.-_ (snd G) v) c x
        ∙ cong (λ t → scale n t x)
            (CommRingStr.·Comm (snd R) (AbGroupStr.-_ (snd G) v) c ∙ c-is-unit)
        ∙ scale-one n x

    cup-comm22 : {A : Type₀} (x y : H 2 A) → cup 2 2 x y ≡ cup 2 2 y x
    cup-comm22 {A} x y = comm⌣ {G'' = R} 2 2 x y
      ∙ nat-transport-loop (λ j → H j A) 4 (+'-comm 2 2)
          (-ₕ^[_·_] {G' = G} 2 2 {k = 4} (cup 2 2 y x))
      ∙ -ₕ^[_·_]-even {G' = G} 2 2 {k = 4} (Sum.inl tt) (cup 2 2 y x)

    cup-assoc222 : {A : Type₀} (x y t : H 2 A)
      → cup 4 2 (cup 2 2 x y) t ≡ cup 2 4 x (cup 2 2 y t)
    cup-assoc222 {A} x y t = assoc⌣ {G'' = CommRing→Ring R} 2 2 2 x y t
      ∙ nat-transport-loop (λ j → H j A) 6 (+'-assoc 2 2 2) (cup 2 4 x (cup 2 2 y t))

    square-zero-scale : {A : Type₀} (r : fst R) (x : H 2 A)
      → cup 2 2 x x ≡ z 4 → cup 2 2 (scale 2 r x) (scale 2 r x) ≡ z 4
    square-zero-scale r x p = scale-product-left 2 2 r x (scale 2 r x)
      ∙ cong (scale 4 r) (scale-product-right 1 2 r x x
         ∙ cong (scale 4 r) p ∙ scale-zero 4 r)
      ∙ scale-zero 4 r

    square-binomial : {A : Type₀} (a b : H 2 A) → cup 2 2 b b ≡ z 4
      → cup 2 2 (add 2 a b) (add 2 a b)
        ≡ add 4 (cup 2 2 a a) (add 4 (cup 2 2 a b) (cup 2 2 a b))
    square-binomial a b b² = distrR⌣ {G'' = CommRing→Ring R} 2 2 a b (add 2 a b)
      ∙ cong₂ (add 4)
          (distrL⌣ {G'' = CommRing→Ring R} 2 2 a a b)
          (distrL⌣ {G'' = CommRing→Ring R} 2 2 b a b
           ∙ cong₂ (add 4) (cup-comm22 b a) b² ∙ rUnitₕ 4 {G = G} (cup 2 2 a b))
      ∙ sym (assocₕ 4 {G = G} (cup 2 2 a a) (cup 2 2 a b) (cup 2 2 a b))

    cube-binomial : {A : Type₀} (a b : H 2 A) → cup 2 2 b b ≡ z 4
      → cup 4 2 (cup 2 2 (add 2 a b) (add 2 a b)) (add 2 a b)
        ≡ add 6 (cup 4 2 (cup 2 2 a a) a)
            (add 6 (cup 4 2 (cup 2 2 a a) b)
              (add 6 (cup 4 2 (cup 2 2 a a) b) (cup 4 2 (cup 2 2 a a) b)))
    cube-binomial {A} a b b² =
      cong (λ t → cup 4 2 t (add 2 a b)) (square-binomial a b b²)
      ∙ distrR⌣ {G'' = CommRing→Ring R} 4 2 aa (add 4 ab ab) (add 2 a b)
      ∙ cong₂ (add 6)
          (distrL⌣ {G'' = CommRing→Ring R} 4 2 aa a b)
          (distrR⌣ {G'' = CommRing→Ring R} 4 2 ab ab (add 2 a b)
           ∙ cong₂ (add 6) mixed mixed)
      ∙ sym (assocₕ 6 {G = G} (cup 4 2 aa a) (cup 4 2 aa b) (add 6 (cup 4 2 aa b) (cup 4 2 aa b)))
      where
      aa ab : H 4 A
      aa = cup 2 2 a a
      ab = cup 2 2 a b
      mixed : cup 4 2 ab (add 2 a b) ≡ cup 4 2 aa b
      mixed = distrL⌣ {G'' = CommRing→Ring R} 4 2 ab a b
        ∙ cong₂ (add 6)
            (cup-assoc222 a b a ∙ cong (cup 2 4 a) (cup-comm22 b a) ∙ sym (cup-assoc222 a a b))
            (cup-assoc222 a b b ∙ cong (cup 2 4 a) b² ∙ ⌣-0ₕ {G'' = CommRing→Ring R} 2 4 a)
        ∙ rUnitₕ 6 {G = G} (cup 4 2 aa b)

  twice : {A : Type₀} (n : ℕ) → H n A → H n A
  twice n x = add n x x

  thrice : {A : Type₀} (n : ℕ) → H n A → H n A
  thrice n x = add n x (twice n x)

  e² : H 4 K₂
  e² = cup 2 2 e e

  e³ : H 6 K₂
  e³ = cup 4 2 e² e

  basis2 : fst R → H 4 K₂
  basis2 r = scale 4 r e²

  basis3 : fst R → H 6 K₂
  basis3 r = scale 6 r e³

  private
    a b : H 2 X
    a = pull 2 snd e
    b = scale 2 c S².γ

  opaque
    μ-e-add : pull 2 μ e ≡ add 2 a b
    μ-e-add = μ-e-decomposition ∙ cong (add 2 a) (scalar-central 1 S².γ c)

    b-square-zero : cup 2 2 b b ≡ z 4
    b-square-zero = square-zero-scale c S².γ (Product.s⌣s≡0 R K₂)

    cross2 : (x : H 2 K₂)
      → cup 2 2 (pull 2 snd x) b ≡ S².cupCoefficient 2 (scale 2 c x)
    cross2 x = scale-product-right 1 2 c (pull 2 snd x) S².γ
      ∙ cong (scale 4 c) (cup-comm22 (pull 2 snd x) S².γ)
      ∙ sym (scale-product-right 1 2 c S².γ (pull 2 snd x))
      ∙ cong (cup 2 2 S².γ) (sym (pull-cup R 0 2 snd (constant c) x))

    cup-comm42 : {A : Type₀} (x : H 4 A) (y : H 2 A)
      → cup 4 2 x y ≡ cup 2 4 y x
    cup-comm42 {A} x y = comm⌣ {G'' = R} 4 2 x y
      ∙ nat-transport-loop (λ j → H j A) 6 (+'-comm 2 4)
          (-ₕ^[_·_] {G' = G} 4 2 {k = 6} (cup 2 4 y x))
      ∙ -ₕ^[_·_]-even {G' = G} 4 2 {k = 6} (Sum.inl tt) (cup 2 4 y x)

    cross4 : (x : H 4 K₂)
      → cup 4 2 (pull 4 snd x) b ≡ S².cupCoefficient 4 (scale 4 c x)
    cross4 x = scale-product-right 3 2 c (pull 4 snd x) S².γ
      ∙ cong (scale 6 c) (cup-comm42 (pull 4 snd x) S².γ)
      ∙ sym (scale-product-right 1 4 c S².γ (pull 4 snd x))
      ∙ cong (cup 2 4 S².γ) (sym (pull-cup R 0 4 snd (constant c) x))

    μ-e² : pull 4 μ e² ≡ Ψ 2 (e² , twice 2 (scale 2 c e))
    μ-e² = pull-cup R 2 2 μ e e
      ∙ cong₂ (cup 2 2) μ-e-add μ-e-add
      ∙ square-binomial a b b-square-zero
      ∙ cong₂ (add 4) (sym (pull-cup R 2 2 snd e e))
          (cong (twice 4) (cross2 e)
           ∙ sym (S².cupCoefficient-add 2 (scale 2 c e) (scale 2 c e)))

    μ-e³ : pull 6 μ e³ ≡ Ψ 4 (e³ , thrice 4 (scale 4 c e²))
    μ-e³ = pull-cup R 4 2 μ e² e
      ∙ cong₂ (cup 4 2)
          (pull-cup R 2 2 μ e e ∙ cong₂ (cup 2 2) μ-e-add μ-e-add) μ-e-add
      ∙ cube-binomial a b b-square-zero
      ∙ cong₂ (add 6)
          (cong (λ t → cup 4 2 t a) (sym (pull-cup R 2 2 snd e e))
           ∙ sym (pull-cup R 4 2 snd e² e))
          (cong (thrice 6)
            (cong (λ t → cup 4 2 t b) (sym (pull-cup R 2 2 snd e e)) ∙ cross4 e²)
           ∙ cong (add 6 (S².cupCoefficient 4 (scale 4 c e²)))
               (sym (S².cupCoefficient-add 4 (scale 4 c e²) (scale 4 c e²)))
           ∙ sym (S².cupCoefficient-add 4 (scale 4 c e²) (twice 4 (scale 4 c e²))))

    scale-commute : {A : Type₀} (n : ℕ) (r t : fst R) (x : H n A)
      → scale n r (scale n t x) ≡ scale n t (scale n r x)
    scale-commute n r t x = scale-mul n r t x
      ∙ cong (λ s → scale n s x) (CommRingStr.·Comm (snd R) r t)
      ∙ sym (scale-mul n t r x)

    scale-thrice : {A : Type₀} (n : ℕ) (r : fst R) (x : H n A)
      → scale n r (thrice n x) ≡ thrice n (scale n r x)
    scale-thrice n r x = scale-add n r x (twice n x)
      ∙ cong (add n (scale n r x)) (scale-add n r x x)

    μ-basis2 : (r : fst R)
      → pull 4 μ (basis2 r) ≡ Ψ 2 (basis2 r , twice 2 (scale 2 c (scalar-e r)))
    μ-basis2 r = pull-cup R 0 4 μ (constant r) e²
      ∙ cong (scale 4 r) μ-e² ∙ Ψ-scale 2 r e² (twice 2 (scale 2 c e))
      ∙ cong (λ w → Ψ 2 (basis2 r , w))
          (scale-add 2 r (scale 2 c e) (scale 2 c e)
           ∙ cong (twice 2) (scale-commute 2 r c e))

    μ-basis3 : (r : fst R)
      → pull 6 μ (basis3 r) ≡ Ψ 4 (basis3 r , thrice 4 (scale 4 c (basis2 r)))
    μ-basis3 r = pull-cup R 0 6 μ (constant r) e³
      ∙ cong (scale 6 r) μ-e³ ∙ Ψ-scale 4 r e³ (thrice 4 (scale 4 c e²))
      ∙ cong (λ w → Ψ 4 (basis3 r , w))
          (scale-thrice 4 r (scale 4 c e²)
           ∙ cong (thrice 4) (scale-commute 4 r c e²))

  opaque
    basis2-isEquiv : isEquiv basis2
    basis2-isEquiv = subst isEquiv (funExt λ r → scale-product-left 2 2 r e e)
      (snd (fst (compGroupEquiv scalar-e-equiv (cup-e-equiv R 2))))

  basis2-equiv : AbGroupEquiv G (HG 4 K₂)
  basis2-equiv = (basis2 , basis2-isEquiv) , makeIsGroupHom
    (λ r t → distrR⌣ {G'' = CommRing→Ring R} 0 4 (constant r) (constant t) e²)

  opaque
    basis3-isEquiv : isEquiv basis3
    basis3-isEquiv = subst isEquiv (funExt λ r → scale-product-left 4 2 r e² e)
      (snd (fst (compGroupEquiv basis2-equiv (cup-e-equiv R 4))))

  basis3-equiv : AbGroupEquiv G (HG 6 K₂)
  basis3-equiv = (basis3 , basis3-isEquiv) , makeIsGroupHom
    (λ r t → distrR⌣ {G'' = CommRing→Ring R} 0 6 (constant r) (constant t) e³)

  left right : (n : ℕ) → H n Q → H n K₂
  left n x = fst (fst (MV.i n) x)
  right n x = snd (fst (MV.i n) x)

  leftHom : (n : ℕ) → AbGroupHom (HG n Q) (HG n K₂)
  leftHom n = left n , makeIsGroupHom (λ x y → cong fst (IsGroupHom.pres· (snd (MV.i n)) x y))

  opaque
    i-diagonal : (n : ℕ) (x : H n Q) → left n x ≡ right n x
    i-diagonal n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) λ f →
      cong ST.∣_∣₂ (funExt λ y → cong f (push (section y)) ∙ cong (f ∘ inr) (μ-section y))

    H6-left-kernel-zero : isInjective (leftHom 6)
    H6-left-kernel-zero x p = H6-i-kernel-zero x (ΣPathP (p , sym (i-diagonal 6 x) ∙ p))

    Δ-kernel-pulls : (n : ℕ) (a b : H n K₂)
      → isInKer (MV.Δ n) (a , b) → pull n snd a ≡ pull n μ b
    Δ-kernel-pulls n a b p =
      GroupTheory.invUniqueL (AbGroup→Group (HG n X)) (sym (Δ-convention n a b) ∙ p)
      ∙ GroupTheory.invInv (AbGroup→Group (HG n X)) (pull n μ b)

    thrice-hom : {A B : Type₀} (n m : ℕ) (h : AbGroupHom (HG n A) (HG m B)) (x : H n A)
      → fst h (thrice n x) ≡ thrice m (fst h x)
    thrice-hom n m h x = IsGroupHom.pres· (snd h) x (twice n x)
      ∙ cong (add m (fst h x)) (IsGroupHom.pres· (snd h) x x)

    basis3-torsion : (r : fst R)
      → thrice 4 (scale 4 c (basis2 r)) ≡ z 4 → thrice 6 (basis3 r) ≡ z 6
    basis3-torsion r p = cong (thrice 6) (sym (scale-product-left 4 2 r e² e))
      ∙ sym (thrice-hom 4 6 h (basis2 r))
      ∙ cong (fst h) zero4 ∙ IsGroupHom.pres1 (snd h)
      where
      h : AbGroupHom (HG 4 K₂) (HG 6 K₂)
      h = fst (fst (cup-e-equiv R 4)) , snd (cup-e-equiv R 4)
      zero4 : thrice 4 (basis2 r) ≡ z 4
      zero4 = scale-c-injective 4
        (scale-thrice 4 c (basis2 r) ∙ p ∙ sym (scale-zero 4 c))

    H6-tors : (x : H 6 Q) → thrice 6 x ≡ z 6
    H6-tors x = H6-left-kernel-zero (thrice 6 x)
      (thrice-hom 6 6 (leftHom 6) x
       ∙ cong (thrice 6) (sym represented) ∙ basis3-torsion r coefficient-zero)
      where
      r : fst R
      r = invEq (fst basis3-equiv) (left 6 x)
      represented : basis3 r ≡ left 6 x
      represented = secEq (fst basis3-equiv) (left 6 x)
      pull-equality : pull 6 snd (basis3 r) ≡ pull 6 μ (basis3 r)
      pull-equality = cong (pull 6 snd) represented
        ∙ Δ-kernel-pulls 6 (left 6 x) (right 6 x)
            (MV.Im-i⊂Ker-Δ 6 (fst (MV.i 6) x) PT.∣ x , refl ∣₁)
        ∙ cong (pull 6 μ) (sym (i-diagonal 6 x) ∙ sym represented)
      coefficient-zero : thrice 4 (scale 4 c (basis2 r)) ≡ z 4
      coefficient-zero = sym (cong snd (equiv-injective (fst (Ψ-equiv 4))
        {x = basis3 r , z 4} {y = basis3 r , thrice 4 (scale 4 c (basis2 r))}
        (Ψ-first 4 (basis3 r) ∙ pull-equality ∙ μ-basis3 r)))

    H6-E-tors : (x : H 6 E) → thrice 6 x ≡ z 6
    H6-E-tors x = cong (thrice 6) (sym (secEq (fst (Q-to-E 6)) x))
      ∙ sym (thrice-hom 6 6 h (invEq (fst (Q-to-E 6)) x))
      ∙ cong (fst h) (H6-tors (invEq (fst (Q-to-E 6)) x))
      ∙ IsGroupHom.pres1 (snd h)
      where
      h : AbGroupHom (HG 6 Q) (HG 6 E)
      h = fst (fst (Q-to-E 6)) , snd (Q-to-E 6)

  addR : fst R → fst R → fst R
  addR = AbGroupStr._+_ (snd G)

  doubleR : fst R → fst R
  doubleR r = addR r r

  twist : fst R → fst R
  twist r = AbGroupStr.-_ (snd G) (mulR c r)

  H5-representative : fst R → H 5 Q
  H5-representative r = fst (MV.d 4) (Ψ 2 (z 4 , scalar-e r))

  H5-representativeHom : AbGroupHom G (HG 5 Q)
  H5-representativeHom = H5-representative , makeIsGroupHom λ r t →
    cong (fst (MV.d 4))
      (cong (Ψ 2) (ΣPathP (sym (rUnitₕ 4 {G = G} (z 4)) , IsGroupHom.pres· (snd scalar-e-equiv) r t))
       ∙ IsGroupHom.pres· (snd (Ψ-equiv 2)) (z 4 , scalar-e r) (z 4 , scalar-e t))
    ∙ IsGroupHom.pres· (snd (MV.d 4)) (Ψ 2 (z 4 , scalar-e r)) (Ψ 2 (z 4 , scalar-e t))

  opaque
    Δ-basis2 : (a : H 4 K₂) (r : fst R)
      → fst (MV.Δ 4) (a , basis2 r)
        ≡ Ψ 2 (add 4 a (neg 4 (basis2 r)) , neg 2 (twice 2 (scale 2 c (scalar-e r))))
    Δ-basis2 a r = Δ-convention 4 a (basis2 r)
      ∙ cong₂ (add 4) (sym (Ψ-first 2 a)) (cong (neg 4) (μ-basis2 r))
      ∙ cong (add 4 (Ψ 2 (a , z 2)))
          (sym (IsGroupHom.presinv (snd (Ψ-equiv 2)) (basis2 r , twice 2 (scale 2 c (scalar-e r)))))
      ∙ sym (IsGroupHom.pres· (snd (Ψ-equiv 2))
          (a , z 2) (neg 4 (basis2 r) , neg 2 (twice 2 (scale 2 c (scalar-e r)))))
      ∙ cong (λ w → Ψ 2 (add 4 a (neg 4 (basis2 r)) , w))
          (lUnitₕ 2 {G = G} (neg 2 (twice 2 (scale 2 c (scalar-e r)))))

    negative-double-coefficient : (r : fst R)
      → neg 2 (twice 2 (scale 2 c (scalar-e r))) ≡ scalar-e (doubleR (twist r))
    negative-double-coefficient r = cong (λ x → neg 2 (twice 2 x)) (scale-mul 2 c r e)
      ∙ GroupTheory.invDistr (AbGroup→Group (HG 2 K₂)) (scalar-e (mulR c r)) (scalar-e (mulR c r))
      ∙ cong (twice 2) (sym (IsGroupHom.presinv (snd scalar-e-equiv) (mulR c r)))
      ∙ sym (IsGroupHom.pres· (snd scalar-e-equiv) (twist r) (twist r))

    twist-surjective : (r : fst R) → twist (mulR v r) ≡ r
    twist-surjective r = cong (λ t → AbGroupStr.-_ (snd G) (mulR t (mulR v r))) c-is-minus-u
      ∙ cong (AbGroupStr.-_ (snd G)) (RingTheory.-DistL· (CommRing→Ring R) u (mulR v r))
      ∙ GroupTheory.invInv (AbGroup→Group G) (mulR u (mulR v r))
      ∙ CommRingStr.·Assoc (snd R) u v r
      ∙ cong (λ t → mulR t r) u-is-unit
      ∙ CommRingStr.·IdL (snd R) r

    H5-R-double : (r : fst R) → H5-representative (doubleR r) ≡ z 5
    H5-R-double r = MV.Im-Δ⊂Ker-d 4 (Ψ 2 (z 4 , scalar-e (doubleR r)))
      PT.∣ ((basis2 (mulR v r) , basis2 (mulR v r)) ,
        (Δ-basis2 (basis2 (mulR v r)) (mulR v r)
         ∙ cong (Ψ 2) (ΣPathP
             (rCancelₕ 4 {G = G} (basis2 (mulR v r))
             , negative-double-coefficient (mulR v r)
               ∙ cong (scalar-e ∘ doubleR) (twist-surjective r))))) ∣₁

    H5-kernel-doubles : (r : fst R) → H5-representative r ≡ z 5
      → PT.∥ Σ[ t ∈ fst R ] doubleR t ≡ r ∥₁
    H5-kernel-doubles r p = PT.map witness
      (MV.Ker-d⊂Im-Δ 4 (Ψ 2 (z 4 , scalar-e r)) p)
      where
      witness : Σ[ ab ∈ H 4 K₂ × H 4 K₂ ] fst (MV.Δ 4) ab ≡ Ψ 2 (z 4 , scalar-e r)
        → Σ[ t ∈ fst R ] doubleR t ≡ r
      witness ((a , b) , q) = twist t , equiv-injective (fst scalar-e-equiv)
        (sym (negative-double-coefficient t) ∙ coefficient)
        where
        t : fst R
        t = invEq (fst basis2-equiv) b
        coefficient : neg 2 (twice 2 (scale 2 c (scalar-e t))) ≡ scalar-e r
        coefficient = cong snd (equiv-injective (fst (Ψ-equiv 2))
          {x = add 4 a (neg 4 (basis2 t)) , neg 2 (twice 2 (scale 2 c (scalar-e t)))}
          {y = z 4 , scalar-e r}
          (sym (Δ-basis2 a t)
           ∙ cong (λ y → fst (MV.Δ 4) (a , y)) (secEq (fst basis2-equiv) b) ∙ q))

    H5-E-double : (r : fst R)
      → fst (fst (Q-to-E 5)) (H5-representative (doubleR r)) ≡ z 5
    H5-E-double r = cong (fst (fst (Q-to-E 5))) (H5-R-double r)
      ∙ IsGroupHom.pres1 (snd (Q-to-E 5))

-- The cokernel presentation over ℤ has two representatives. The library
-- Bool group has true as its identity; its supplied isomorphism sends
-- true to 0 and false to 1 in ℤGroup/2.
module Integral where
  module C = Cohomology ℤCommRing
  open C using (H; HG; G; add; z; doubleR; H5-representative;
    H5-representativeHom; H5-R; H5-R-double; H5-kernel-doubles; Q-to-E)

  Bool→H5 : Bool.Bool → H 5 Q
  Bool→H5 Bool.true = z 5
  Bool→H5 Bool.false = H5-representative (Int.pos 1)

  opaque
    generator-double-zero : add 5 (H5-representative (Int.pos 1)) (H5-representative (Int.pos 1)) ≡ z 5
    generator-double-zero = sym (IsGroupHom.pres· (snd H5-representativeHom) (Int.pos 1) (Int.pos 1))
      ∙ H5-R-double (Int.pos 1)

  Bool→H5-hom : GroupHom BoolGroup (AbGroup→Group (HG 5 Q))
  Bool→H5-hom = Bool→H5 , makeIsGroupHom λ
    { Bool.true y → sym (lUnitₕ 5 {G = G} (Bool→H5 y))
    ; Bool.false Bool.true → sym (rUnitₕ 5 {G = G} (Bool→H5 Bool.false))
    ; Bool.false Bool.false → sym generator-double-zero }

  opaque
    integer-double : (r : Int.ℤ) → Int._·_ (Int.pos 2) r ≡ doubleR r
    integer-double r = Int.·DistL+ (Int.pos 1) (Int.pos 1) r

    even-class-zero : (r : Int.ℤ) → Int.isEven r ≡ Bool.true → H5-representative r ≡ z 5
    even-class-zero r p = cong H5-representative (snd witness ∙ integer-double (fst witness))
      ∙ H5-R-double (fst witness)
      where
      witness : Σ[ t ∈ Int.ℤ ] r ≡ Int._·_ (Int.pos 2) t
      witness = IntEven.isEvenTrue r p

    odd-class-generator : (r : Int.ℤ) → Int.isEven r ≡ Bool.false
      → H5-representative r ≡ H5-representative (Int.pos 1)
    odd-class-generator r p = cong H5-representative
        (snd witness ∙ cong (Int._+_ (Int.pos 1)) (integer-double (fst witness)))
      ∙ IsGroupHom.pres· (snd H5-representativeHom) (Int.pos 1) (doubleR (fst witness))
      ∙ cong (add 5 (H5-representative (Int.pos 1))) (H5-R-double (fst witness))
      ∙ rUnitₕ 5 {G = G} (H5-representative (Int.pos 1))
      where
      witness : Σ[ t ∈ Int.ℤ ] r ≡ Int._+_ (Int.pos 1) (Int._·_ (Int.pos 2) t)
      witness = IntEven.isEvenFalse r p

    Bool→H5-injective : isInjective Bool→H5-hom
    Bool→H5-injective Bool.true p = refl
    Bool→H5-injective Bool.false p = PT.rec (Bool.isSetBool _ _)
      (λ { (r , q) → Empty.rec (Bool.false≢true
          (IntEven.trueIsEven (Int.pos 1) (r , sym q ∙ sym (integer-double r)))) })
      (H5-kernel-doubles (Int.pos 1) p)

    parity-representative : (r : Int.ℤ)
      → Σ[ b ∈ Bool.Bool ] Bool→H5 b ≡ H5-representative r
    parity-representative r = Sum.rec
      (λ p → Bool.true , sym (even-class-zero r p))
      (λ p → Bool.false , sym (odd-class-generator r p))
      (Bool.dichotomyBool (Int.isEven r))

    Bool→H5-surjective : isSurjective Bool→H5-hom
    Bool→H5-surjective x = PT.map
      (λ { (r , p) → fst (parity-representative r) , snd (parity-representative r) ∙ p }) (H5-R x)

    Bool≃H5 : GroupEquiv BoolGroup (AbGroup→Group (HG 5 Q))
    Bool≃H5 = BijectionIsoToGroupEquiv (bijIso Bool→H5-hom Bool→H5-injective Bool→H5-surjective)

    H5-ℤ : AbGroupEquiv (HG 5 Q) (ℤAbGroup/ 2)
    H5-ℤ = compGroupEquiv (invGroupEquiv Bool≃H5) (GroupIso→GroupEquiv Bool≅ℤGroup/2)

    H5-E-ℤ : AbGroupEquiv (HG 5 E) (ℤAbGroup/ 2)
    H5-E-ℤ = compGroupEquiv (invGroupEquiv (Q-to-E 5)) H5-ℤ

open Cohomology public using (H6-tors; H6-E-tors; H5-R; H5-R-double)
open Integral public using (H5-ℤ; H5-E-ℤ)
