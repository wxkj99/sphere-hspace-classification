{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.Assembly where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
import Cubical.Data.Bool as Bool
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Data.Fin.Base using (fone)
open import Cubical.HITs.Sn
open import Cubical.HITs.Susp using (north)
open import Cubical.HITs.Pushout
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.Properties
open import Cubical.Homotopy.Group.SuspensionMap using (suspMap; suspMapπ'; suspMapπ'Hom; isConnectedSuspMap)
open import Cubical.Homotopy.Group.PinSn using (πₙ'Sⁿ-gen-by-idfun)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; homPresℤ·; rUnitℤ·; rUnitℤ·ℤ)
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Homotopy.Group.Pi4S3.Summary using (π₄S³≃ℤ/2ℤ)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.Group.Instances.Bool using (BoolGroup)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤGroup/_; Bool≅ℤGroup/2)
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2; ℤTorsion)
open import Cubical.Cohomology.EilenbergMacLane.Base
import Cubical.Homotopy.EilenbergMacLane.GroupStructure as EMG
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
import Cubical.Data.Empty as Empty
import Cubical.ZCohomology.Base as Z
import Cubical.ZCohomology.GroupStructure as ZG
open import Pi5S3.Summary using (π₅S³≅ℤ/2)
open import Pi5S3.Sequence using (π₅S⁴≅ℤ/2)
open import Sphere.CoverPushout using (E)
import Sphere.CoverCohomology as Cover
open import Sphere.Moore using (M₄; M₄∙; incl; incl∙; deg2; deg2∙; coeffMap)
import Sphere.Moore as Moore
import Sphere.EMDetect as Detect
import Sphere.EMHom as EMHom
import Sphere.CoeffGen as CoeffGen
import Sphere.EMEval as EMEval
open import Sphere.CofibExact using (Exact; module Cofibre; module FibreConnectivity; connected-from-loops)

open import Sphere.H5Norm using (v; H5-E-ℤAb)

-- Throughout, π'Gr n X means π_{n+1}(X).
-- Coefficient change in (G1) is precisely Moore.coeffMap 5 φ;
-- v is the shared, integer-coefficient-normalized H5Norm.v.

E∙ : Pointed₀
E∙ = E , north , refl

K₃∙ : Pointed₀
K₃∙ = Z.coHomK 3 , ZG.0ₖ 3

truncation∙ : S₊∙ 3 →∙ K₃∙
truncation∙ = TR.∣_∣ₕ , refl

projection∙ : E∙ →∙ S₊∙ 3
projection∙ = fst , refl

πAb : (n : ℕ) → Pointed₀ → AbGroup ℓ-zero
πAb n X = Group→AbGroup (π'Gr (suc n) X) (π'-comm n)

opaque
  E-connected : isConnected 5 E
  E-connected = Detect.truncation-connected 4 (S₊ 3) (ZG.0ₖ 3)

  -- A group in degree n+1 vanishes on an n-type.
  truncated-π-zero : ∀ {ℓ} (n : ℕ) (X : Pointed ℓ)
    → isOfHLevel (2 + n) (typ X) → isContr (π' (suc n) X)
  truncated-π-zero n X h = isOfHLevelRetractFromIso 0
    (fst (π'Gr≅πGr n X))
    (ST.∣ snd ((Ω^ (suc n)) X) ∣₂ , ST.elim
      (λ _ → isProp→isSet (ST.squash₂ _ _))
      (λ p → cong ST.∣_∣₂ (loops-prop _ p)))
    where
    loops-prop : isProp (typ ((Ω^ (suc n)) X))
    loops-prop = hLevΩ+ 1 (suc n)
      (subst (λ r → isOfHLevel r (typ X)) (+-comm 1 (suc n)) h)

  K₃-hlevel : (m : ℕ) → isOfHLevel (5 + m) (typ K₃∙)
  K₃-hlevel zero = TR.isOfHLevelTrunc 5
  K₃-hlevel (suc m) = isOfHLevelSuc (5 + m) (K₃-hlevel m)

  K₃-high-zero : (m : ℕ) → isContr (π' (4 + m) K₃∙)
  K₃-high-zero m = truncated-π-zero (3 + m) K₃∙ (K₃-hlevel m)

module CoverLES = π'LES truncation∙

opaque
  projection-injective : (m : ℕ) → isInjective (π'∘∙Hom (3 + m) projection∙)
  projection-injective m x p = PT.rec (ST.squash₂ _ _)
    (λ { (y , q) → sym q
      ∙ cong (fst (CoverLES.B→fib (3 + m)))
          (isContr→isProp (K₃-high-zero (suc m)) y (1π' (5 + m)))
      ∙ IsGroupHom.pres1 (snd (CoverLES.B→fib (3 + m))) })
    (CoverLES.Ker-fib→A⊂Im-B→fib (3 + m) x p)

  projection-surjective : (m : ℕ) → isSurjective (π'∘∙Hom (3 + m) projection∙)
  projection-surjective m x = CoverLES.Ker-A→B⊂Im-fib→A (3 + m) x
    (isContr→isProp (K₃-high-zero m) _ _)

  -- This equivalence has the actual projection-induced hom as its map.
  πE≅πS³ : (m : ℕ) → GroupEquiv (π'Gr (3 + m) E∙) (π'Gr (3 + m) (S₊∙ 3))
  πE≅πS³ m = BijectionIsoToGroupEquiv (bijIso
    (π'∘∙Hom (3 + m) projection∙) (projection-injective m) (projection-surjective m))

  π₄E≅ℤ/2 : GroupEquiv (π'Gr 3 E∙) (ℤGroup/ 2)
  π₄E≅ℤ/2 = compGroupEquiv (πE≅πS³ 0) π₄S³≃ℤ/2ℤ

  π₅E≅ℤ/2 : GroupEquiv (π'Gr 4 E∙) (ℤGroup/ 2)
  π₅E≅ℤ/2 = compGroupEquiv (πE≅πS³ 1) π₅S³≅ℤ/2

  incl-connected : isConnectedFun 5 incl
  incl-connected = inrConnected 5 (λ _ → tt) deg2
    (isConnected→isConnectedFun 5 (sphereConnected 4))

  incl-π₄-surjective : isSurjective (π'∘∙Hom 3 incl∙)
  incl-π₄-surjective = connectedFun→π'Surj 3 incl∙ incl-connected

  π₄M₄-double-zero : (x : π' 4 M₄∙) → ·π' 3 x x ≡ 1π' 4
  π₄M₄-double-zero x = PT.rec (ST.squash₂ _ _)
    (λ { (a , p) → subst (λ y → ·π' 3 y y ≡ 1π' 4) p (image-double-zero a) })
    (incl-π₄-surjective x)
    where
    image-double-zero : (a : π' 4 (S₊∙ 4))
      → ·π' 3 (fst (π'∘∙Hom 3 incl∙) a) (fst (π'∘∙Hom 3 incl∙) a) ≡ 1π' 4
    image-double-zero a = cong (fst d ∘ fst h) (snd cyclic)
      ∙ cong (fst d) (homPresℤ· h ST.∣ idfun∙ (S₊∙ 4) ∣₂ (fst cyclic))
      ∙ homPresℤ· d (fst h ST.∣ idfun∙ (S₊∙ 4) ∣₂) (fst cyclic)
      ∙ cong (fst cyclic ℤ[ π'Gr 3 M₄∙ ]·_) doubled
      ∙ rUnitℤ· (π'Gr 3 M₄∙) (fst cyclic)
      where
      cyclic : Σ[ k ∈ ℤ ] a ≡ (k ℤ[ π'Gr 3 (S₊∙ 4) ]· ST.∣ idfun∙ (S₊∙ 4) ∣₂)
      cyclic = πₙ'Sⁿ-gen-by-idfun 3 a
      h : GroupHom (π'Gr 3 (S₊∙ 4)) (π'Gr 3 M₄∙)
      h = π'∘∙Hom 3 incl∙
      d : AbGroupHom (πAb 2 M₄∙) (πAb 2 M₄∙)
      d = Moore.doubleHom (πAb 2 M₄∙)
      doubled : fst d (fst h ST.∣ idfun∙ (S₊∙ 4) ∣₂) ≡ 1π' 4
      doubled = cong (fst d ∘ ST.∣_∣₂)
        (∘∙-idˡ incl∙ ∙ sym (∘∙-idʳ incl∙))
        ∙ Moore.M2′-restriction M₄∙ Moore.M1 (idfun∙ M₄∙)

-- Elementary algebra used in Steps 3 and 6.
module Multiples (A : AbGroup ℓ-zero) where
  private
    module A = AbGroupStr (snd A)
  mul = Detect.ℕ-multiple A

  opaque
    mul-zero : (n : ℕ) → mul n A.0g ≡ A.0g
    mul-zero zero = refl
    mul-zero (suc n) = cong (A._+_ A.0g) (mul-zero n) ∙ A.+IdL A.0g

    mul-add : (m n : ℕ) (x : fst A) → mul (m + n) x ≡ A._+_ (mul m x) (mul n x)
    mul-add zero n x = sym (A.+IdL (mul n x))
    mul-add (suc m) n x = cong (A._+_ x) (mul-add m n x)
      ∙ A.+Assoc x (mul m x) (mul n x)

    mul-compose : (m n : ℕ) (x : fst A) → mul (m · n) x ≡ mul m (mul n x)
    mul-compose zero n x = refl
    mul-compose (suc m) n x = mul-add n (m · n) x
      ∙ cong (A._+_ (mul n x)) (mul-compose m n x)

opaque
  exact-annihilated : {A B C : AbGroup ℓ-zero}
    (u : AbGroupHom A B) (w : AbGroupHom B C) → Exact u w
    → (m n : ℕ) → Detect.Annihilated A m → Detect.Annihilated C n
    → Detect.Annihilated B (m · n)
  exact-annihilated {A} {B} {C} u w ex m n za zc x =
    Multiples.mul-compose B m n x ∙ PT.rec (AbGroupStr.is-set (snd B) _ _)
      (λ { (a , p) → cong (Detect.ℕ-multiple B m) (sym p)
        ∙ Detect.annihilated-image u m za a })
      (ex (Detect.ℕ-multiple B n x) .fst
        (Detect.hom-multiple w n x ∙ zc (fst w x)))

  mod2-double-zero : (x : fst ℤ/2)
    → AbGroupStr._+_ (snd ℤ/2) x x ≡ AbGroupStr.0g (snd ℤ/2)
  mod2-double-zero x = cong (λ y → AbGroupStr._+_ (snd ℤ/2) y y)
      (sym (Iso.sec (fst Bool≅ℤGroup/2) x))
    ∙ sym (IsGroupHom.pres· (snd Bool≅ℤGroup/2) b b)
    ∙ cong (Iso.fun (fst Bool≅ℤGroup/2)) (bool-double b)
    ∙ IsGroupHom.pres1 (snd Bool≅ℤGroup/2)
    where
    b : Bool.Bool
    b = Iso.inv (fst Bool≅ℤGroup/2) x
    bool-double : (b : Bool.Bool) → GroupStr._·_ (snd BoolGroup) b b ≡ Bool.true
    bool-double Bool.false = refl
    bool-double Bool.true = refl

  mod2-annihilated : Detect.Annihilated ℤ/2 2
  mod2-annihilated x = cong (AbGroupStr._+_ (snd ℤ/2) x)
    (AbGroupStr.+IdR (snd ℤ/2) x) ∙ mod2-double-zero x

  π₄E-annihilated : Detect.Annihilated (πAb 2 E∙) 2
  π₄E-annihilated = Detect.annihilated-equiv (invGroupEquiv π₄E≅ℤ/2) 2 mod2-annihilated

  π₅E-annihilated : Detect.Annihilated (πAb 3 E∙) 2
  π₅E-annihilated = Detect.annihilated-equiv (invGroupEquiv π₅E≅ℤ/2) 2 mod2-annihilated

  π₄M₄-annihilated : Detect.Annihilated (πAb 2 M₄∙) 2
  π₄M₄-annihilated x = cong (·π' 3 x) (GroupStr.·IdR (snd (π'Gr 3 M₄∙)) x)
    ∙ π₄M₄-double-zero x

opaque
  set-representative : ∀ {ℓ} {A : Type ℓ} (x : ST.∥ A ∥₂)
    → PT.∥ Σ[ a ∈ A ] ST.∣ a ∣₂ ≡ x ∥₁
  set-representative = ST.elim (λ _ → isProp→isSet PT.squash₁)
    (λ a → PT.∣ a , refl ∣₁)

  -- A homomorphism onto the nonidentity element of a two-element
  -- group is surjective. No representative is chosen from a truncation.
  hits-Bool-generator : {G H : Group₀} (e : GroupEquiv H BoolGroup)
    (h : GroupHom G H) (a : fst G)
    → fst h a ≡ invEq (fst e) Bool.false → isSurjective h
  hits-Bool-generator {G} {H} e h a p x = subst (isInIm h)
    (retEq (fst e) x) (hit (fst (fst e) x))
    where
    hit : (b : Bool.Bool) → isInIm h (invEq (fst e) b)
    hit Bool.false = PT.∣ a , p ∣₁
    hit Bool.true = PT.∣ GroupStr.1g (snd G) ,
      IsGroupHom.pres1 (snd h) ∙ sym (IsGroupHom.pres1 (snd (invGroupEquiv e))) ∣₁

opaque
  bool-generator-nonzero : {G : Group₀} (e : GroupEquiv G BoolGroup)
    → invEq (fst e) Bool.false ≡ GroupStr.1g (snd G) → Empty.⊥
  bool-generator-nonzero e p = Bool.false≢true
    (sym (secEq (fst e) Bool.false) ∙ cong (fst (fst e)) p ∙ IsGroupHom.pres1 (snd e))

  nonzero-is-generator : {G : Group₀} (e : GroupEquiv G BoolGroup)
    (x : fst G) → (x ≡ GroupStr.1g (snd G) → Empty.⊥)
    → x ≡ invEq (fst e) Bool.false
  nonzero-is-generator e x nx = sym (retEq (fst e) x)
    ∙ cong (invEq (fst e)) (other (fst (fst e) x)
      (λ p → nx (sym (retEq (fst e) x) ∙ cong (invEq (fst e)) p
        ∙ IsGroupHom.pres1 (snd (invGroupEquiv e)))))
    where
    other : (b : Bool.Bool) → (b ≡ Bool.true → Empty.⊥) → b ≡ Bool.false
    other Bool.false _ = refl
    other Bool.true p = Empty.rec (p refl)

  two-element-injective-is-equiv : {G H : Group₀}
    (eG : GroupEquiv G BoolGroup) (eH : GroupEquiv H BoolGroup)
    (h : GroupHom G H) → isInjective h → isEquiv (fst h)
  two-element-injective-is-equiv eG eH h inj = snd (fst (BijectionIsoToGroupEquiv
    (bijIso h inj (hits-Bool-generator eH h (invEq (fst eG) Bool.false)
      (nonzero-is-generator eH (fst h (invEq (fst eG) Bool.false))
        (λ p → bool-generator-nonzero eG (inj _ p)))))))

π₄E≅Bool : GroupEquiv (π'Gr 3 E∙) BoolGroup
π₄E≅Bool = compGroupEquiv π₄E≅ℤ/2 (GroupIso→GroupEquiv (invGroupIso Bool≅ℤGroup/2))

ζ : π' 4 E∙
ζ = invEq (fst π₄E≅Bool) Bool.false

GoodMap : (M₄∙ →∙ E∙) → Type₀
GoodMap g = isSurjective (π'∘∙Hom 3 g)

GeneratorMap : (M₄∙ →∙ E∙) → Type₀
GeneratorMap g = ST.∣ g ∘∙ incl∙ ∣₂ ≡ ζ

opaque
  generator-map-onto : (g : M₄∙ →∙ E∙) → GeneratorMap g → GoodMap g
  generator-map-onto g p = hits-Bool-generator π₄E≅Bool
    (π'∘∙Hom 3 g) ST.∣ incl∙ ∣₂ p

  generator-map-exists : PT.∥ Σ[ g ∈ (M₄∙ →∙ E∙) ] GeneratorMap g ∥₁
  generator-map-exists = PT.rec PT.squash₁ extend-generator (set-representative ζ)
    where
    extend-generator : Σ[ g₀ ∈ (S₊∙ 4 →∙ E∙) ] ST.∣ g₀ ∣₂ ≡ ζ
      → PT.∥ Σ[ g ∈ (M₄∙ →∙ E∙) ] GeneratorMap g ∥₁
    extend-generator (g₀ , p) = PT.map
      (λ { (g , r) → g , cong ST.∣_∣₂ r ∙ p })
      (Moore.M2′ E∙ E-connected g₀
        (sym (cong (·π' 3 ST.∣ g₀ ∣₂)
            (GroupStr.·IdR (snd (π'Gr 3 E∙)) ST.∣ g₀ ∣₂))
          ∙ π₄E-annihilated ST.∣ g₀ ∣₂))

  good-map-exists : PT.∥ Σ[ g ∈ (M₄∙ →∙ E∙) ] GoodMap g ∥₁
  good-map-exists = PT.map (λ { (g , p) → g , generator-map-onto g p }) generator-map-exists

-- The coefficient hom in Step 2 sends the nonidentity element to the
-- supplied two-torsion coefficient. BoolGroup's identity is true.
two-torsion-hom : (A : AbGroup ℓ-zero) (a : fst A)
  → AbGroupStr._+_ (snd A) a a ≡ AbGroupStr.0g (snd A)
  → GroupHom BoolGroup (AbGroup→Group A)
fst (two-torsion-hom A a aa) Bool.true = AbGroupStr.0g (snd A)
fst (two-torsion-hom A a aa) Bool.false = a
snd (two-torsion-hom A a aa) = makeIsGroupHom λ
  { Bool.true Bool.true → sym (AbGroupStr.+IdL (snd A) (AbGroupStr.0g (snd A)))
  ; Bool.true Bool.false → sym (AbGroupStr.+IdL (snd A) a)
  ; Bool.false Bool.true → sym (AbGroupStr.+IdR (snd A) a)
  ; Bool.false Bool.false → sym aa }

coefficient-at-generator : (A : AbGroup ℓ-zero) (a : fst A)
  → AbGroupStr._+_ (snd A) a a ≡ AbGroupStr.0g (snd A)
  → AbGroupHom (πAb 2 E∙) A
coefficient-at-generator A a aa = compGroupHom
  (GroupEquiv→GroupHom π₄E≅Bool) (two-torsion-hom A a aa)

opaque
  coefficient-at-generator-β : (A : AbGroup ℓ-zero) (a : fst A)
    (aa : AbGroupStr._+_ (snd A) a a ≡ AbGroupStr.0g (snd A))
    → fst (coefficient-at-generator A a aa) ζ ≡ a
  coefficient-at-generator-β A a aa = cong (fst (two-torsion-hom A a aa))
    (secEq (fst π₄E≅Bool) Bool.false)

-- The positive-degree cohomology LES of the mapping cone, with
-- Mayer--Vietoris' minus sign recorded explicitly.
module ConeCohomology (g : M₄∙ →∙ E∙) (A : AbGroup ℓ-zero) where
  module V = MV A Unit E M₄ (λ _ → tt) (fst g)
  private
    C = cofib (fst g)

  jH : (n : ℕ) → AbGroupHom (coHomGr n A C) (coHomGr n A E)
  jH n = coHomHom n inr

  gH : (n : ℕ) → AbGroupHom (coHomGr n A E) (coHomGr n A M₄)
  gH n = coHomHom n (fst g)

  opaque
    i-snd : (n : ℕ) (x : coHom n A C) → snd (fst (V.i n) x) ≡ fst (jH n) x
    i-snd n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

    i-shape : (n : ℕ) (x : coHom (suc n) A C)
      → fst (V.i (suc n)) x ≡ (0ₕ (suc n) , fst (jH (suc n)) x)
    i-shape n x = ΣPathP (Moore.unit-zero A n (fst (fst (V.i (suc n)) x)) , i-snd (suc n) x)

    Δ-shape : (n : ℕ) (x : coHom (suc n) A E)
      → fst (V.Δ (suc n)) (0ₕ (suc n) , x) ≡ -ₕ_ {n = suc n} (fst (gH (suc n)) x)
    Δ-shape n x = cong (λ z → z -[ suc n ]ₕ fst (gH (suc n)) x)
      (IsGroupHom.pres1 (snd (coHomHom {G = A} (suc n) (λ (_ : M₄) → tt))))
      ∙ zero-minus (fst (gH (suc n)) x)
      where
      zero-minus : (y : coHom (suc n) A M₄)
        → (0ₕ (suc n) -[ suc n ]ₕ y) ≡ -ₕ_ {n = suc n} y
      zero-minus = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
        (λ f → cong ST.∣_∣₂ (funExt λ a → EMG.lUnitₖ {G = A} (suc n) (EMG.-ₖ_ {G = A} {n = suc n} (f a))))

    Δ-negative : (n : ℕ) (x : coHom (suc n) A E)
      → fst (V.Δ (suc n)) (0ₕ (suc n) , -ₕ_ {n = suc n} x) ≡ fst (gH (suc n)) x
    Δ-negative n x = Δ-shape n (-ₕ_ {n = suc n} x)
      ∙ cong (-ₕ_ {n = suc n}) (IsGroupHom.presinv (snd (gH (suc n))) x)
      ∙ GroupTheory.invInv (AbGroup→Group (coHomGr (suc n) A M₄)) (fst (gH (suc n)) x)

    g-j-zero : (n : ℕ) (x : coHom (suc n) A C)
      → fst (gH (suc n)) (fst (jH (suc n)) x) ≡ 0ₕ (suc n)
    g-j-zero n x = sym (GroupTheory.invInv (AbGroup→Group (coHomGr (suc n) A M₄)) y)
      ∙ cong (-ₕ_ {n = suc n})
        (sym (Δ-shape n (fst (jH (suc n)) x))
          ∙ cong (fst (V.Δ (suc n))) (sym (i-shape n x))
          ∙ V.Im-i⊂Ker-Δ (suc n) (fst (V.i (suc n)) x) PT.∣ x , refl ∣₁)
      ∙ GroupTheory.inv1g (AbGroup→Group (coHomGr (suc n) A M₄))
      where
      y : coHom (suc n) A M₄
      y = fst (gH (suc n)) (fst (jH (suc n)) x)

    g-kernel→j-image : (n : ℕ) (x : coHom (suc n) A E)
      → isInKer (gH (suc n)) x → isInIm (jH (suc n)) x
    g-kernel→j-image n x p = PT.map
      (λ { (c , q) → c , sym (i-snd (suc n) c) ∙ cong snd q })
      (V.Ker-Δ⊂Im-i (suc n) (0ₕ (suc n) , x)
        (Δ-shape n x ∙ cong (-ₕ_ {n = suc n}) p
          ∙ GroupTheory.inv1g (AbGroup→Group (coHomGr (suc n) A M₄))))

    j-kernel→d-image : (n : ℕ) (x : coHom (2 + n) A C)
      → isInKer (jH (2 + n)) x → isInIm (V.d (suc n)) x
    j-kernel→d-image n x p = V.Ker-i⊂Im-d (suc n) x
      (i-shape (suc n) x ∙ cong (0ₕ (2 + n) ,_) p)

    d-g-zero : (n : ℕ) (x : coHom (suc n) A E)
      → fst (V.d (suc n)) (fst (gH (suc n)) x) ≡ 0ₕ (2 + n)
    d-g-zero n x = V.Im-Δ⊂Ker-d (suc n) (fst (gH (suc n)) x)
      PT.∣ (0ₕ (suc n) , -ₕ_ {n = suc n} x) , Δ-negative n x ∣₁

    g-onto→j-injective : (n : ℕ) → isSurjective (gH (suc n)) → isInjective (jH (2 + n))
    g-onto→j-injective n onto x p = PT.rec (ST.squash₂ _ _)
      (λ { (y , q) → sym q ∙ PT.rec (ST.squash₂ _ _)
        (λ { (z , r) → cong (fst (V.d (suc n))) (sym r) ∙ d-g-zero n z })
        (onto y) }) (j-kernel→d-image n x p)

opaque
  mod2-preimage-nonzero : {G : Group₀} (e : GroupEquiv G (ℤGroup/ 2))
    → invEq (fst e) fone ≡ GroupStr.1g (snd G) → Empty.⊥
  mod2-preimage-nonzero e p = Bool.false≢true
    (cong (Iso.inv (fst Bool≅ℤGroup/2))
      (sym (secEq (fst e) fone) ∙ cong (fst (fst e)) p ∙ IsGroupHom.pres1 (snd e)))

  v-nonzero : v ≡ 0ₕ 5 → Empty.⊥
  v-nonzero = mod2-preimage-nonzero H5-E-ℤAb

  v-double-zero : (v +[ 5 ]ₕ v) ≡ 0ₕ 5
  v-double-zero = sym (cong (_+ₕ_ {n = 5} {G = ℤAbGroup} v) (rUnitₕ 5 v))
    ∙ Detect.annihilated-equiv (invGroupEquiv H5-E-ℤAb) 2 mod2-annihilated v

  u-nonzero : Moore.u ≡ 0ₕ 5 → Empty.⊥
  u-nonzero p = PT.rec Empty.isProp⊥
    (λ { (k , q) → mod2-preimage-nonzero Moore.M3-ℤ-H⁵
      (sym q ∙ cong (k ℤ[ AbGroup→Group (coHomGr 5 ℤAbGroup M₄) ]·_) p
        ∙ rUnitℤ· (AbGroup→Group (coHomGr 5 ℤAbGroup M₄)) k) })
    (Moore.u-generates (invEq (fst Moore.M3-ℤ-H⁵) fone))

opaque
  integer-hom-ext : {A : AbGroup ℓ-zero} (f h : AbGroupHom ℤAbGroup A)
    → fst f (pos 1) ≡ fst h (pos 1) → f ≡ h
  integer-hom-ext {A} f h p = GroupHom≡ (funExt λ k →
    cong (fst f) (sym (rUnitℤ·ℤ k)) ∙ homPresℤ· f (pos 1) k
    ∙ cong (k ℤ[ AbGroup→Group A ]·_) p
    ∙ sym (homPresℤ· h (pos 1) k)
    ∙ cong (fst h) (rUnitℤ·ℤ k))

  boundary-kernel→double : (A : AbGroup ℓ-zero) (a : fst A)
    → fst (Moore.boundary-values A) a ≡ 0ₕ 5 → isInIm (Moore.doubleHom A) a
  boundary-kernel→double A a p = PT.map
    (λ { (b , q) → invEq (fst e) b ,
      sym (IsGroupHom.pres· (snd (invGroupEquiv e)) b b)
      ∙ cong (invEq (fst e)) q
      ∙ cong (invEq (fst e)) (sym (Moore.sphere-coeff-map A 3 a))
      ∙ retEq (fst e) a })
    (Moore.δ-kernel→double A (Moore.sphereClass A 3 a) p)
    where
    e : AbGroupEquiv A (coHomGr 4 A (S₊ 4))
    e = Moore.sphere-coeff-equiv A 3

  boundary-double→kernel : (A : AbGroup ℓ-zero) (a : fst A)
    → isInIm (Moore.doubleHom A) a → fst (Moore.boundary-values A) a ≡ 0ₕ 5
  boundary-double→kernel A a p = Moore.δ-double→kernel A (Moore.sphereClass A 3 a)
    (PT.map (λ { (b , q) → Moore.sphereClass A 3 b ,
      sym (Moore.sphereClass-add A 3 b b) ∙ cong (Moore.sphereClass A 3) q }) p)

-- Steps 1 and 3 for an extension which is onto in degree 4.
-- Existence of such an extension is established separately below.
module MappingCone (g : M₄∙ →∙ E∙) (onto : isSurjective (π'∘∙Hom 3 g)) where
  module Cone = Cofibre M₄∙ E∙ g
  C∙ : Pointed₀
  C∙ = Cone.C

  opaque
    g-connected : isConnectedFun 5 (fst g)
    g-connected = FibreConnectivity.conn-of-π-surj M₄∙ E∙ g Moore.M1 E-connected onto

    C-connected : isConnected 6 (typ C∙)
    C-connected = isConnectedCofib 4 g-connected

  module ExactCone = Cone.Comparison Moore.M1 g-connected

  opaque
    π₅C-annihilated : Detect.Annihilated (πAb 3 C∙) 4
    π₅C-annihilated = exact-annihilated
      {A = πAb 3 E∙} {B = πAb 3 C∙} {C = πAb 2 M₄∙}
      (π'∘∙Hom 4 Cone.j) (ExactCone.boundary 3 (1 , refl))
      (ExactCone.boundary-exact-C 3 (1 , refl)) 2 2
      π₅E-annihilated π₄M₄-annihilated

    π₅C-Ω-annihilated : Detect.Annihilated (Detect.P 3 C∙) 4
    π₅C-Ω-annihilated = Detect.annihilated-equiv
      (GroupIso→GroupEquiv (π'Gr≅πGr 4 C∙)) 4 π₅C-annihilated

    π₅C-to-ℤ-zero : (h : AbGroupHom (Detect.P 3 C∙) ℤAbGroup)
      (x : fst (Detect.P 3 C∙)) → fst h x ≡ pos 0
    π₅C-to-ℤ-zero h x = sym (cong fst (snd (ℤTorsion 3) (fst h x , p)))
      where
      p : Detect.ℕ-multiple ℤAbGroup 4 (fst h x) ≡ pos 0
      p = sym (Detect.hom-multiple h 4 x)
        ∙ cong (fst h) (π₅C-Ω-annihilated x) ∙ IsGroupHom.pres1 (snd h)

    H5-C-ℤ-zero : (x : coHom 5 ℤAbGroup (typ C∙)) → x ≡ 0ₕ 5
    H5-C-ℤ-zero = EMHom.Hⁿ-conn-zero 3 C∙ C-connected ℤAbGroup π₅C-to-ℤ-zero

  module Hℤ = ConeCohomology g ℤAbGroup

  opaque
    H5-g-ℤ-injective : isInjective (Hℤ.gH 5)
    H5-g-ℤ-injective x p = PT.rec (ST.squash₂ _ _)
      (λ { (c , q) → sym q ∙ cong (fst (Hℤ.jH 5)) (H5-C-ℤ-zero c)
        ∙ IsGroupHom.pres1 (snd (Hℤ.jH 5)) })
      (Hℤ.g-kernel→j-image 4 x p)

    H5-g-ℤ-isEquiv : isEquiv (fst (Hℤ.gH 5))
    H5-g-ℤ-isEquiv = two-element-injective-is-equiv
      (compGroupEquiv H5-E-ℤAb (GroupIso→GroupEquiv (invGroupIso Bool≅ℤGroup/2)))
      (compGroupEquiv Moore.M3-ℤ-H⁵ (GroupIso→GroupEquiv (invGroupIso Bool≅ℤGroup/2)))
      (Hℤ.gH 5) H5-g-ℤ-injective

  H5-g-ℤ-equiv : AbGroupEquiv (coHomGr 5 ℤAbGroup E) (coHomGr 5 ℤAbGroup M₄)
  H5-g-ℤ-equiv = (fst (Hℤ.gH 5) , H5-g-ℤ-isEquiv) , snd (Hℤ.gH 5)

  opaque
    g-v-is-u : coHomFun {G = ℤAbGroup} 5 (fst g) v ≡ Moore.u
    g-v-is-u = nonzero-is-generator e (fst (Hℤ.gH 5) v)
      (λ p → v-nonzero (H5-g-ℤ-injective v p))
      ∙ sym (nonzero-is-generator e Moore.u u-nonzero)
      where
      e : GroupEquiv (AbGroup→Group (coHomGr 5 ℤAbGroup M₄)) BoolGroup
      e = compGroupEquiv Moore.M3-ℤ-H⁵ (GroupIso→GroupEquiv (invGroupIso Bool≅ℤGroup/2))

    H5-g-onto : (A : AbGroup ℓ-zero) → isSurjective (coHomHom {G = A} 5 (fst g))
    H5-g-onto A x = PT.map
      (λ { (φ , p) → coeffMap 5 φ v ,
        sym (Moore.M4-pullback φ 5 (fst g) v)
        ∙ cong (coeffMap 5 φ) g-v-is-u ∙ p })
      (Moore.M4-coefficient-generated A x)

    H6-j-injective : (A : AbGroup ℓ-zero)
      → isInjective (coHomHom {G = A} 6 (fst Cone.j))
    H6-j-injective A = ConeCohomology.g-onto→j-injective g A 4 (H5-g-onto A)

    -- In the integral group this is also the equation 2v=0. Proving
    -- it after the already-injective restriction avoids expanding EM
    -- addition at degree 5; coefficient composition then gives Step 4.
    double-coefficient-v-zero : coeffMap 5 (Moore.doubleHom ℤAbGroup) v ≡ 0ₕ 5
    double-coefficient-v-zero = H5-g-ℤ-injective _
      (sym (Moore.M4-pullback (Moore.doubleHom ℤAbGroup) 5 (fst g) v)
        ∙ cong (coeffMap 5 (Moore.doubleHom ℤAbGroup)) g-v-is-u
        ∙ Moore.boundary-values-natural (Moore.doubleHom ℤAbGroup) (pos 1)
        ∙ boundary-double→kernel ℤAbGroup (pos 2) PT.∣ pos 1 , refl ∣₁)

-- The exponent portion of Step 6. Freudenthal is only surjective
-- for π₅S³ → π₆S⁴; no injectivity is asserted at this edge of the range.
opaque
  annihilated-surjection : {A B : AbGroup ℓ-zero} (h : AbGroupHom A B)
    → isSurjective h → (n : ℕ) → Detect.Annihilated A n → Detect.Annihilated B n
  annihilated-surjection {B = B} h onto n z x = PT.rec (AbGroupStr.is-set (snd B) _ _)
    (λ { (a , p) → cong (Detect.ℕ-multiple B n) (sym p) ∙ Detect.annihilated-image h n z a })
    (onto x)

  suspension-π₅S³-surjective : isSurjective (suspMapπ'Hom {A = S₊∙ 3} 4)
  suspension-π₅S³-surjective = ST.elim (λ _ → isProp→isSet PT.squash₁)
    (λ f → PT.map (λ { (a , p) → ST.∣ a ∣₂ , cong ST.∣_∣₂ p })
      (isConnectedSuc→isSurjection (isConnectedSuspMap 4 2) f))

  π₆S⁴-annihilated : Detect.Annihilated (πAb 4 (S₊∙ 4)) 2
  π₆S⁴-annihilated = annihilated-surjection
    {A = πAb 3 (S₊∙ 3)} {B = πAb 4 (S₊∙ 4)}
    (suspMapπ'Hom 4) suspension-π₅S³-surjective 2
    (Detect.annihilated-equiv (invGroupEquiv π₅S³≅ℤ/2) 2 mod2-annihilated)

  suspension-π₅S⁴-isEquiv : isEquiv (suspMapπ' 4 {A = S₊∙ 4})
  suspension-π₅S⁴-isEquiv = subst isEquiv
    (funExt (ST.elim (λ _ → ST.isSetPathImplicit) (λ _ → refl)))
    (isoToIsEquiv (compIso TR.setTruncTrunc2Iso
      (compIso (connectedTruncIso 2 (suspMap {A = S₊∙ 4} 4)
        (isConnectedFunSubtr 2 1 (suspMap {A = S₊∙ 4} 4) (isConnectedSuspMap 4 3)))
        (invIso TR.setTruncTrunc2Iso))))

suspension-π₅S⁴-equiv : GroupEquiv (π'Gr 4 (S₊∙ 4)) (π'Gr 5 (S₊∙ 5))
suspension-π₅S⁴-equiv = (suspMapπ' 4 , suspension-π₅S⁴-isEquiv) , snd (suspMapπ'Hom 4)

opaque
  π₆S⁵-annihilated : Detect.Annihilated (πAb 4 (S₊∙ 5)) 2
  π₆S⁵-annihilated = Detect.annihilated-equiv
    (compGroupEquiv (invGroupEquiv π₅S⁴≅ℤ/2) suspension-π₅S⁴-equiv) 2 mod2-annihilated

module MooreCone = Cofibre (S₊∙ 4) M₄∙ incl∙
module MooreExact = MooreCone.Comparison (sphereConnected 4) incl-connected

opaque
  π₆-cofib-incl-annihilated : Detect.Annihilated (πAb 4 MooreCone.C) 2
  π₆-cofib-incl-annihilated = TR.rec {n = 1}
    (isPropΠ λ _ → ST.squash₂ _ _)
    (λ p → Detect.annihilated-equiv
      (invGroupEquiv (π'Iso 5 (isoToEquiv e , p))) 2 π₆S⁵-annihilated)
    (isConnectedPath 1 (isConnectedSubtr 2 4 (sphereConnected 5))
      (Iso.fun e (pt MooreCone.C)) (ptSn 5) .fst)
    where
    e : Iso (typ MooreCone.C) (S₊ 5)
    e = Iso-cofibInr-Susp deg2∙

  π₆M₄-annihilated : Detect.Annihilated (πAb 4 M₄∙) 4
  π₆M₄-annihilated = exact-annihilated
    {A = πAb 4 (S₊∙ 4)} {B = πAb 4 M₄∙} {C = πAb 4 MooreCone.C}
    (π'∘∙Hom 5 incl∙) (π'∘∙Hom 5 MooreCone.j) (MooreExact.cofib-exact 5 (0 , refl))
    2 2 π₆S⁴-annihilated π₆-cofib-incl-annihilated

-- A two-by-two cardinality certificate (the allowed weaker U3 form):
-- the kernel is an image of Bool and the quotient embeds in a group
-- equivalent to ℤ/2. No lift of η₅ or compatibility with q is asserted.
π₆S⁴-source-equiv : GroupEquiv BoolGroup (π'Gr 4 (S₊∙ 3))
π₆S⁴-source-equiv = compGroupEquiv (GroupIso→GroupEquiv Bool≅ℤGroup/2)
  (invGroupEquiv π₅S³≅ℤ/2)

π₆S⁴-from-Bool : GroupHom BoolGroup (π'Gr 5 (S₊∙ 4))
π₆S⁴-from-Bool = compGroupHom (GroupEquiv→GroupHom π₆S⁴-source-equiv) (suspMapπ'Hom 4)

opaque
  π₆S⁴-from-Bool-surjective : isSurjective π₆S⁴-from-Bool
  π₆S⁴-from-Bool-surjective x = PT.map
    (λ { (a , p) → invEq (fst π₆S⁴-source-equiv) a ,
      cong (suspMapπ' 4) (secEq (fst π₆S⁴-source-equiv) a) ∙ p })
    (suspension-π₅S³-surjective x)

  π₆-cofib-incl≅ℤ/2 : PT.∥ GroupEquiv (π'Gr 5 MooreCone.C) (ℤGroup/ 2) ∥₁
  π₆-cofib-incl≅ℤ/2 = TR.rec {n = 1} PT.squash₁
    (λ p → PT.∣ compGroupEquiv (π'Iso 5 (isoToEquiv e , p))
      (compGroupEquiv (invGroupEquiv suspension-π₅S⁴-equiv) π₅S⁴≅ℤ/2) ∣₁)
    (isConnectedPath 1 (isConnectedSubtr 2 4 (sphereConnected 5))
      (Iso.fun e (pt MooreCone.C)) (ptSn 5) .fst)
    where
    e : Iso (typ MooreCone.C) (S₊ 5)
    e = Iso-cofibInr-Susp deg2∙

  moore-pi6-cardinality : PT.∥
    (Σ[ s ∈ GroupHom BoolGroup (π'Gr 5 (S₊∙ 4)) ] isSurjective s)
    × GroupEquiv (π'Gr 5 MooreCone.C) (ℤGroup/ 2)
    × Exact (π'∘∙Hom 5 incl∙) (π'∘∙Hom 5 MooreCone.j) ∥₁
  moore-pi6-cardinality = PT.map
    (λ e → (π₆S⁴-from-Bool , π₆S⁴-from-Bool-surjective) , e , MooreExact.cofib-exact 5 (0 , refl))
    π₆-cofib-incl≅ℤ/2

-- Connectivity reconstruction in the one concrete degree required by
-- Step 4. All five loop spaces use the library's left-iterated convention.
opaque
  connected6-π5→connected7 : (X : Pointed₀)
    → isConnected 6 (typ X) → isContr (π 5 X) → isConnected 7 (typ X)
  connected6-π5→connected7 X c trivial =
    connected-from-loops 5 X (isConnectedSubtr 2 4 c)
      (connected-from-loops 4 (Ω X) (isConnectedSubtr 2 3 c1)
        (connected-from-loops 3 ((Ω^ 2) X) (isConnectedSubtr 2 2 c2)
          (connected-from-loops 2 ((Ω^ 3) X) (isConnectedSubtr 2 1 c3)
            (connected-from-loops 1 ((Ω^ 4) X) c4 c5))))
    where
    c1 : isConnected 5 (typ (Ω X))
    c1 = isConnectedPath 5 c (pt X) (pt X)
    c2 : isConnected 4 (typ ((Ω^ 2) X))
    c2 = isConnectedPath 4 c1 refl refl
    c3 : isConnected 3 (typ ((Ω^ 3) X))
    c3 = isConnectedPath 3 c2 refl refl
    c4 : isConnected 2 (typ ((Ω^ 4) X))
    c4 = isConnectedPath 2 c3 refl refl
    c5 : isConnected 2 (typ ((Ω^ 5) X))
    c5 = isOfHLevelRetractFromIso 0 (invIso TR.setTruncTrunc2Iso) trivial

H4Surjective : (M₄∙ →∙ E∙) → Type₁
H4Surjective g = (A : AbGroup ℓ-zero) → isSurjective (coHomHom {G = A} 4 (fst g))

-- Step 2 separated from the evaluation implementation. These are
-- ordinary generic lemma arguments, not additional assumptions on Main.
-- The concrete EMEval instantiation below discharges all four interfaces.
module Step2Proof
  (evaluate : (X : Pointed₀) (A : AbGroup ℓ-zero) → coHom 4 A (typ X)
    → GroupHom (π'Gr 3 X) (AbGroup→Group A))
  (realise : (X : Pointed₀) → isConnected 5 (typ X) → (A : AbGroup ℓ-zero)
    → (ψ : GroupHom (π'Gr 3 X) (AbGroup→Group A))
    → PT.∥ Σ[ c ∈ coHom 4 A (typ X) ] fst (evaluate X A c) ≡ fst ψ ∥₁)
  (natural : (X Y : Pointed₀) (A : AbGroup ℓ-zero) (h : X →∙ Y)
    (c : coHom 4 A (typ Y)) (β : S₊∙ 4 →∙ X)
    → fst (evaluate X A (coHomFun {G = A} 4 (fst h) c)) ST.∣ β ∣₂
      ≡ fst (evaluate Y A c) ST.∣ h ∘∙ β ∣₂)
  (sphere-injective : (A : AbGroup ℓ-zero) (x y : coHom 4 A (S₊ 4))
    → fst (evaluate (S₊∙ 4) A x) ST.∣ idfun∙ (S₊∙ 4) ∣₂
      ≡ fst (evaluate (S₊∙ 4) A y) ST.∣ idfun∙ (S₊∙ 4) ∣₂
    → x ≡ y)
  where

  opaque
    H4-g-surjective : (g : M₄∙ →∙ E∙) → GeneratorMap g → H4Surjective g
    H4-g-surjective g gen A x = PT.map
      (λ { (c , p) → c , restrict-mono {x = coHomFun {G = A} 4 (fst g) c} {y = x}
        (sphere-injective A _ _
          (natural (S₊∙ 4) M₄∙ A incl∙ (coHomFun {G = A} 4 (fst g) c) (idfun∙ (S₊∙ 4))
            ∙ cong (fst (evaluate M₄∙ A (coHomFun {G = A} 4 (fst g) c)))
                (cong ST.∣_∣₂ (∘∙-idˡ incl∙))
            ∙ natural M₄∙ E∙ A g c incl∙
            ∙ cong (fst (evaluate E∙ A c)) gen
            ∙ funExt⁻ p ζ ∙ coefficient-at-generator-β A a aa
            ∙ sym (cong (fst (evaluate M₄∙ A x)) (cong ST.∣_∣₂ (∘∙-idˡ incl∙)))
            ∙ sym (natural (S₊∙ 4) M₄∙ A incl∙ x (idfun∙ (S₊∙ 4))))) })
      (realise E∙ E-connected A (coefficient-at-generator A a aa))
      where
      a : fst A
      a = fst (evaluate M₄∙ A x) ST.∣ incl∙ ∣₂
      aa : AbGroupStr._+_ (snd A) a a ≡ AbGroupStr.0g (snd A)
      aa = sym (IsGroupHom.pres· (snd (evaluate M₄∙ A x)) ST.∣ incl∙ ∣₂ ST.∣ incl∙ ∣₂)
        ∙ cong (fst (evaluate M₄∙ A x)) (π₄M₄-double-zero ST.∣ incl∙ ∣₂)
        ∙ IsGroupHom.pres1 (snd (evaluate M₄∙ A x))
      restrict-mono : isMono (coHomHom {G = A} 4 incl)
      restrict-mono = isInjective→isMono (coHomHom {G = A} 4 incl) (Moore.restriction-injective A)

module ConcreteStep2 = Step2Proof EMEval.ev₄-hom EMEval.eval-surj₄
  (λ X Y → EMEval.pullback₄-representative Y X)
  (λ A x y → isoFunInjective (equivToIso (fst (EMEval.ev-id-equiv A))) x y)

H4-g-surjective : (g : M₄∙ →∙ E∙) → GeneratorMap g → H4Surjective g
H4-g-surjective = ConcreteStep2.H4-g-surjective

G : AbGroup ℓ-zero
G = πAb 4 (S₊∙ 3)

moore-to-G : (g : M₄∙ →∙ E∙) → AbGroupHom (πAb 4 M₄∙) G
moore-to-G g = compGroupHom (π'∘∙Hom 5 g) (GroupEquiv→GroupHom (πE≅πS³ 2))

opaque
  factors-through-double : (A : AbGroup ℓ-zero) (φ : AbGroupHom ℤAbGroup A)
    (a : fst A) → AbGroupStr._+_ (snd A) a a ≡ fst φ (pos 1)
    → φ ≡ compGroupHom (Moore.doubleHom ℤAbGroup) (Moore.integer-coefficient A a)
  factors-through-double A φ a p = integer-hom-ext φ _
    (sym p ∙ sym (IsGroupHom.pres· (snd ψ) (pos 1) (pos 1)
      ∙ cong₂ (AbGroupStr._+_ (snd A))
          (Moore.integer-coefficient-one A a) (Moore.integer-coefficient-one A a)))
    where
    ψ : AbGroupHom ℤAbGroup A
    ψ = Moore.integer-coefficient A a

module WithCoefficients
  (coeff-gen-E : (A : AbGroup ℓ-zero) (x : coHom 5 A E)
    → PT.∥ Σ[ φ ∈ AbGroupHom ℤAbGroup A ] coeffMap 5 φ v ≡ x ∥₁)
  (H6-E-tors-group : (A : AbGroup ℓ-zero) (x : coHom 6 A E)
    → _+ₕ_ {n = 6} {G = A} x (_+ₕ_ {n = 6} {G = A} x x) ≡ 0ₕ 6)
  where

  module ForMap (g : M₄∙ →∙ E∙) (onto : GoodMap g) where
    module Cone = MappingCone g onto
    open Cone using (C∙; C-connected; g-v-is-u)

    opaque
      coefficient-kernel-zero : (A : AbGroup ℓ-zero) (φ : AbGroupHom ℤAbGroup A)
        → coHomFun {G = A} 5 (fst g) (coeffMap 5 φ v) ≡ 0ₕ 5
        → coeffMap 5 φ v ≡ 0ₕ 5
      coefficient-kernel-zero A φ p = PT.rec (ST.squash₂ _ _)
        (λ { (a , q) → cong (λ ψ → coeffMap 5 ψ v) (factors-through-double A φ a q)
          ∙ CoeffGen.coeff-comp 5 (Moore.doubleHom ℤAbGroup) (Moore.integer-coefficient A a) v
          ∙ cong (coeffMap 5 (Moore.integer-coefficient A a)) Cone.double-coefficient-v-zero
          ∙ IsGroupHom.pres1 (snd (Moore.coeffHom E 5 (Moore.integer-coefficient A a))) })
        (boundary-kernel→double A (fst φ (pos 1))
          (sym (Moore.boundary-values-natural φ (pos 1))
            ∙ cong (coeffMap 5 φ) (sym g-v-is-u)
            ∙ Moore.M4-pullback φ 5 (fst g) v ∙ p))

      -- Step 4: precisely the coefficient-generation assumption (G1).
      H5-g-injective : (A : AbGroup ℓ-zero)
        → isInjective (coHomHom {G = A} 5 (fst g))
      H5-g-injective A x p = PT.rec (ST.squash₂ _ _)
        (λ { (φ , q) → sym q ∙ coefficient-kernel-zero A φ
          (cong (coHomFun {G = A} 5 (fst g)) q ∙ p) })
        (coeff-gen-E A x)

      -- Once Step 2 has supplied surjectivity in degree 4, the LES and
      -- the preceding kernel calculation make degree-5 cohomology zero.
      H5-C-zero : (A : AbGroup ℓ-zero)
        → isSurjective (coHomHom {G = A} 4 (fst g))
        → (x : coHom 5 A (typ C∙)) → x ≡ 0ₕ 5
      H5-C-zero A onto4 x = ConeCohomology.g-onto→j-injective g A 3 onto4 x
        (H5-g-injective A (coHomFun {G = A} 5 (fst Cone.Cone.j) x)
          (ConeCohomology.g-j-zero g A 4 x))

      -- Step 5 before applying EM detection: restriction is injective
      -- because H⁵(g;A) is onto; (G3) then annihilates H⁶(C;A).
      H6-C-torsion : (A : AbGroup ℓ-zero) → Detect.Annihilated (coHomGr 6 A (typ C∙)) 3
      H6-C-torsion A x = Cone.H6-j-injective A _
        (Detect.hom-multiple (coHomHom {G = A} 6 (fst Cone.Cone.j)) 3 x
          ∙ cong (λ z → y +[ 6 ]ₕ (y +[ 6 ]ₕ z)) (rUnitₕ 6 y)
          ∙ H6-E-tors-group A y)
        where
        y : coHom 6 A E
        y = coHomFun {G = A} 6 (fst Cone.Cone.j) x

      π5-C-trivial : H4Surjective g → isContr (π 5 C∙)
      π5-C-trivial h4 = 1π 5 , λ x → sym
        (sym (AbGroupStr.+IdR (snd (Detect.P 3 C∙)) x)
          ∙ Detect.detect-torsion 3 C∙ C-connected 1
            (λ z → rUnitₕ 5 z ∙ H5-C-zero (Detect.P 3 C∙) (h4 (Detect.P 3 C∙)) z) x)

      C-connected7 : H4Surjective g → isConnected 7 (typ C∙)
      C-connected7 h4 = connected6-π5→connected7 C∙ C-connected (π5-C-trivial h4)

      π6-C-annihilated : H4Surjective g → Detect.Annihilated (πAb 4 C∙) 3
      π6-C-annihilated h4 = Detect.annihilated-equiv
        (GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr 5 C∙))) 3
        (Detect.detect-torsion 4 C∙ (C-connected7 h4) 3 (H6-C-torsion (Detect.P 4 C∙)))

      twelve-annihilates-E : H4Surjective g → Detect.Annihilated (πAb 4 E∙) 12
      twelve-annihilates-E h4 = exact-annihilated
        {A = πAb 4 M₄∙} {B = πAb 4 E∙} {C = πAb 4 C∙}
        (π'∘∙Hom 5 g) (π'∘∙Hom 5 Cone.Cone.j)
        (Cone.ExactCone.cofib-exact 5 (0 , refl)) 4 3
        π₆M₄-annihilated (π6-C-annihilated h4)

      four-torsion-in-image-E : H4Surjective g → (x : π' 6 E∙)
        → Detect.ℕ-multiple (πAb 4 E∙) 4 x ≡ 1π' 6
        → isInIm (π'∘∙Hom 5 g) x
      four-torsion-in-image-E h4 x p = Cone.ExactCone.cofib-exact 5 (0 , refl) x .fst
        (sym (cong (·π' 5 y) (π6-C-annihilated h4 y)
          ∙ GroupStr.·IdR (snd (π'Gr 5 C∙)) y)
          ∙ sym (Detect.hom-multiple jH 4 x)
          ∙ cong (fst jH) p ∙ IsGroupHom.pres1 (snd jH))
        where
        jH : AbGroupHom (πAb 4 E∙) (πAb 4 C∙)
        jH = π'∘∙Hom 5 Cone.Cone.j
        y : π' 6 C∙
        y = fst jH x

      twelve-annihilates-given-Step2 : H4Surjective g → Detect.Annihilated G 12
      twelve-annihilates-given-Step2 h4 = Detect.annihilated-equiv (πE≅πS³ 2) 12
        (twelve-annihilates-E h4)

      four-torsion-in-image-given-Step2 : H4Surjective g → (x : fst G)
        → Detect.ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G)
        → isInIm (moore-to-G g) x
      four-torsion-in-image-given-Step2 h4 x p = PT.map
        (λ { (a , q) → a , cong (fst (fst e)) q ∙ secEq (fst e) x })
        (four-torsion-in-image-E h4 (invEq (fst e) x)
          (sym (Detect.hom-multiple (GroupEquiv→GroupHom (invGroupEquiv e)) 4 x)
            ∙ cong (invEq (fst e)) p ∙ IsGroupHom.pres1 (snd (invGroupEquiv e))))
        where
        e : GroupEquiv (π'Gr 5 E∙) (AbGroup→Group G)
        e = πE≅πS³ 2

-- The two coefficient assumptions are discharged by the checked module.
module Main = WithCoefficients CoeffGen.coeff-gen-E CoeffGen.H6-E-tors-group

-- U1. Closed: no module parameters or additional hypotheses remain.
opaque
  twelve-annihilates : (x : fst G)
    → Detect.ℕ-multiple G 12 x ≡ AbGroupStr.0g (snd G)
  twelve-annihilates = PT.rec (isPropΠ λ _ → AbGroupStr.is-set (snd G) _ _)
    (λ { (g , gen) → Main.ForMap.twelve-annihilates-given-Step2 g
      (generator-map-onto g gen) (H4-g-surjective g gen) }) generator-map-exists

  -- U2. For every extension of the chosen generator, the four-torsion
  -- lies in its image. Existence of one fixed such extension is below.
  four-torsion-in-image : (g : M₄∙ →∙ E∙) → GeneratorMap g → (x : fst G)
    → Detect.ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G)
    → isInIm (moore-to-G g) x
  four-torsion-in-image g gen = Main.ForMap.four-torsion-in-image-given-Step2 g
    (generator-map-onto g gen) (H4-g-surjective g gen)

  image-is-four-torsion : (g : M₄∙ →∙ E∙) (x : fst G)
    → isInIm (moore-to-G g) x
    → Detect.ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G)
  image-is-four-torsion g x = PT.rec (AbGroupStr.is-set (snd G) _ _)
    (λ { (a , p) → cong (Detect.ℕ-multiple G 4) (sym p)
      ∙ Detect.annihilated-image (moore-to-G g) 4 π₆M₄-annihilated a })

  -- The quantifier order records one map working simultaneously for all
  -- four-torsion elements, rather than choosing a different map per x.
  moore-map-with-four-torsion-image : PT.∥ Σ[ g ∈ (M₄∙ →∙ E∙) ]
    GeneratorMap g × ((x : fst G)
      → (Detect.ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G) → isInIm (moore-to-G g) x)
        × (isInIm (moore-to-G g) x → Detect.ℕ-multiple G 4 x ≡ AbGroupStr.0g (snd G))) ∥₁
  moore-map-with-four-torsion-image = PT.map
    (λ { (g , gen) → g , gen , λ x → four-torsion-in-image g gen x , image-is-four-torsion g x })
    generator-map-exists
