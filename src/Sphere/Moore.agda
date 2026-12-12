{-# OPTIONS --safe --cubical --no-import-sorts --guardedness --lossy-unification #-}
module Sphere.Moore where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Functions.Embedding using (isEquiv→isEmbedding)
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Sn
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.EilenbergMacLane1 using (emloop)
open import Cubical.HITs.Susp using (north; south; merid; toSusp; ·Suspσ)
open import Cubical.HITs.Pushout
import Cubical.HITs.Truncation as TR
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Loopspace using (Ω→)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.Homotopy.EilenbergMacLane.GroupStructure
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Properties using (module GroupTheory)
open import Cubical.Algebra.Group.IsomorphismTheorems using (kerNormalSubgroup; isoThm1; surjImIso)
open import Cubical.Algebra.Group.QuotientGroup using (Hom/Iso)
open import Cubical.Algebra.Group.Exact using (Exact4)
open import Cubical.Algebra.Group.Instances.Unit using (UnitGroup₀; →UnitHom)
open import Cubical.Algebra.Group.Instances.Int using (ℤGroup)
open import Cubical.Algebra.Group.ZAction using (_ℤ[_]·_; distrℤ·; homPresℤ·; rUnitℤ·ℤ; ℤ/imIso)
open import Cubical.Algebra.AbGroup.Instances.Int using (ℤAbGroup)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2; ℤTorsion)
open import Cubical.Data.Int using (ℤ; pos)
open import Cubical.Algebra.Group.Subgroup using (Subgroup→Group; kerSubgroup; imNormalSubgroup)
open import Cubical.Algebra.AbGroup.Properties using (addGroupHom; _/Im_; _/^_; _[_]ₜ; multₗHom)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn
open import Cubical.Cohomology.EilenbergMacLane.Groups.Unit
open import Cubical.Cohomology.EilenbergMacLane.MayerVietoris using (module MV)

private
  variable
    ℓ ℓ' ℓA ℓB : Level

open Iso

deg2∙ : S₊∙ 4 →∙ S₊∙ 4
deg2∙ = ∙Π (idfun∙ (S₊∙ 4)) (idfun∙ (S₊∙ 4))

deg2 : S₊ 4 → S₊ 4
deg2 = fst deg2∙

M₄ : Type₀
M₄ = cofib deg2

M₄∙ : Pointed₀
M₄∙ = cofib∙ deg2

incl : S₊ 4 → M₄
incl = inr

incl∙ : S₊∙ 4 →∙ M₄∙
incl∙ = incl , sym (push (ptSn 4))

q : M₄ → S₊ 5
q (inl _) = north
q (inr _) = south
q (push a i) = merid a i

q∙ : M₄∙ →∙ S₊∙ 5
q∙ = q , refl

opaque
  -- isConnected is indexed two above classical connectivity.
  M1 : isConnected 5 M₄
  M1 = isConnectedCofib 3
    (isConnectedFunCancel' deg2 (λ _ → tt) 4
      (isConnected→isConnectedFun 5 (sphereConnected 4))
      (isConnected→isConnectedFun 4 (isConnectedSubtr 4 1 (sphereConnected 4))))

  deg2-precompose : (Y : Pointed ℓ) (x : S₊∙ 4 →∙ Y)
    → ST.∣ x ∘∙ deg2∙ ∣₂ ≡ ·π' 3 ST.∣ x ∣₂ ST.∣ x ∣₂
  deg2-precompose Y x =
    IsGroupHom.pres· (snd (π'∘∙Hom 3 x))
      ST.∣ idfun∙ (S₊∙ 4) ∣₂ ST.∣ idfun∙ (S₊∙ 4) ∣₂
    ∙ cong₂ (·π' 3) (cong ST.∣_∣₂ (∘∙-idˡ x))
                         (cong ST.∣_∣₂ (∘∙-idˡ x))

  -- A simply connected target makes the choice of pointing irrelevant
  -- after propositional truncation.  The stated 3-connectivity suffices.
  pointing-irrelevant : {A : Pointed ℓA} {Y : Pointed ℓB}
    → isConnected 5 (typ Y) → (f : typ A → typ Y)
    → (p r : f (pt A) ≡ pt Y)
    → PT.∥ _≡_ {A = A →∙ Y} (f , p) (f , r) ∥₁
  pointing-irrelevant connected f p r =
    TR.rec PT.squash₁ (λ h → PT.∣ ΣPathP (refl , h) ∣₁)
      (isConnectedPath 1
        (isConnectedPath 2 (isConnectedSubtr 3 2 connected) _ _) p r .fst)

-- The actual pushout recursor, before truncating existence.
extend-null : (Y : Pointed ℓ) (x : S₊∙ 4 →∙ Y)
  → x ∘∙ deg2∙ ≡ const∙ (S₊∙ 4) Y → M₄∙ →∙ Y
fst (extend-null Y x h) (inl _) = pt Y
fst (extend-null Y x h) (inr a) = fst x a
fst (extend-null Y x h) (push a i) = fst (h (~ i)) a
snd (extend-null Y x h) = refl

opaque
  M2′ : (Y : Pointed ℓ) → isConnected 5 (typ Y)
    → (x : S₊∙ 4 →∙ Y)
    → ·π' 3 ST.∣ x ∣₂ ST.∣ x ∣₂ ≡ 1π' 4
    → PT.∥ Σ[ g ∈ (M₄∙ →∙ Y) ] (g ∘∙ incl∙ ≡ x) ∥₁
  M2′ Y connected x doubled-zero =
    PT.rec PT.squash₁
      (λ h → PT.map (λ e → extend-null Y x h , e)
        (pointing-irrelevant {A = S₊∙ 4} {Y = Y} connected (fst x)
          (snd (extend-null Y x h ∘∙ incl∙)) (snd x)))
      (fun ST.PathIdTrunc₀Iso (deg2-precompose Y x ∙ doubled-zero))

doubleHom : (G : AbGroup ℓ) → AbGroupHom G G
doubleHom G = addGroupHom G G idGroupHom idGroupHom

TwoTorsion : (G : AbGroup ℓ) → AbGroup ℓ
TwoTorsion G = Group→AbGroup
  (Subgroup→Group (AbGroup→Group G) (kerSubgroup (doubleHom G)))
  (λ x y → Σ≡Prop (λ _ → AbGroupStr.is-set (snd G) _ _)
    (AbGroupStr.+Comm (snd G) (fst x) (fst y)))

opaque
  twoTorsion-equiv : {G : AbGroup ℓ} {H : AbGroup ℓ'}
    → AbGroupEquiv G H → AbGroupEquiv (TwoTorsion G) (TwoTorsion H)
  twoTorsion-equiv {G = G} {H = H} e = isoToEquiv tiso
    , makeIsGroupHom (λ x y → Σ≡Prop (λ _ → AbGroupStr.is-set (snd H) _ _)
        (IsGroupHom.pres· (snd e) (fst x) (fst y)))
    where
    lift-hom : {A : AbGroup ℓA} {B : AbGroup ℓB}
      → AbGroupHom A B → fst (TwoTorsion A) → fst (TwoTorsion B)
    lift-hom h (x , p) = fst h x ,
      sym (IsGroupHom.pres· (snd h) x x)
      ∙ cong (fst h) p ∙ IsGroupHom.pres1 (snd h)
    tiso : Iso (fst (TwoTorsion G)) (fst (TwoTorsion H))
    fun tiso = lift-hom (GroupEquiv→GroupHom e)
    inv tiso = lift-hom (GroupEquiv→GroupHom (invGroupEquiv e))
    sec tiso x = Σ≡Prop (λ _ → AbGroupStr.is-set (snd H) _ _) (secEq (fst e) (fst x))
    ret tiso x = Σ≡Prop (λ _ → AbGroupStr.is-set (snd G) _ _) (retEq (fst e) (fst x))

opaque
  double-image-equiv : {A : AbGroup ℓA} {B : AbGroup ℓB}
    (e : AbGroupEquiv A B) (x : fst B)
    → isInIm (doubleHom A) (invEq (fst e) x) → isInIm (doubleHom B) x
  double-image-equiv e x = PT.map
    (λ { (y , p) → fst (fst e) y ,
      sym (IsGroupHom.pres· (snd e) y y)
      ∙ cong (fst (fst e)) p ∙ secEq (fst e) x })

  double-image-inverse : {A : AbGroup ℓA} {B : AbGroup ℓB}
    (e : AbGroupEquiv A B) (x : fst B)
    → isInIm (doubleHom B) x → isInIm (doubleHom A) (invEq (fst e) x)
  double-image-inverse e x = PT.map
    (λ { (y , p) → invEq (fst e) y ,
      sym (IsGroupHom.pres· (snd (invGroupEquiv e)) y y)
      ∙ cong (invEq (fst e)) p })

module _ (G : AbGroup ℓ) where
  private
    module V = MV G Unit (S₊ 4) (S₊ 4) (λ _ → tt) deg2

  δ : AbGroupHom (coHomGr 4 G (S₊ 4)) (coHomGr 5 G M₄)
  δ = V.d 4

  opaque
    -- Desuspension identifies the suspension sum with pointwise addition.
    -- Normalizing the value at north uses only connected elimination.
    deg2-H⁴ : (x : coHom 4 G (S₊ 4))
      → coHomFun 4 deg2 x ≡ _+ₕ_ {n = 4} x x
    deg2-H⁴ = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      (Sⁿ-connElim 2 (isConnectedSubtr 2 3 (isConnectedEM {G' = G} 4))
        (λ _ → ST.squash₂ _ _) (0ₖ {G = G} 4)
        λ p → normalized (SⁿFun 2 (0ₖ {G = G} 4) p) {f-north = refl})
      where
      down-equiv : AbGroupEquiv (coHomGr 4 G (S₊ 4)) (coHomGr 3 G (S₊ 3))
      down-equiv = invGroupEquiv (Hⁿ[Sⁿ,G]≅Hⁿ⁺¹[Sⁿ⁺¹,G] G 2)

      loops : (a : S₊ 3)
        → cong deg2 (toSusp (S₊∙ 3) a)
         ≡ toSusp (S₊∙ 3) a ∙ toSusp (S₊∙ 3) a
      loops a = ·Suspσ (idfun∙ (S₊∙ 4)) (idfun∙ (S₊∙ 4)) a
        ∙ cong₂ _∙_ (sym (rUnit (toSusp (S₊∙ 3) a)))
                      (sym (rUnit (toSusp (S₊∙ 3) a)))

      normalized : (f : S₊ 4 → EM G 4) {f-north : f north ≡ 0ₖ {G = G} 4}
        → ST.∣ f ∘ deg2 ∣₂ ≡ _+ₕ_ {n = 4} ST.∣ f ∣₂ ST.∣ f ∣₂
      normalized f {f-north} = invEq (_ , isEquiv→isEmbedding (fst down-equiv .snd) _ _)
        (cong ST.∣_∣₂ (funExt λ a →
           cong (ΩEM+1→EM-gen {G = G} 3 (f north))
             (cong (cong f) (loops a)
              ∙ cong-∙ f (toSusp (S₊∙ 3) a) (toSusp (S₊∙ 3) a))
           ∙ gen-hom (f north) f-north _ _)
         ∙ sym (IsGroupHom.pres· (snd down-equiv) ST.∣ f ∣₂ ST.∣ f ∣₂))
        where
        gen-hom : (b : EM G 4) → b ≡ 0ₖ {G = G} 4 → (p r : b ≡ b)
          → ΩEM+1→EM-gen {G = G} 3 b (p ∙ r)
           ≡ (ΩEM+1→EM-gen {G = G} 3 b p +[ 3 ]ₖ ΩEM+1→EM-gen {G = G} 3 b r)
        gen-hom b h = J (λ b h → (p r : b ≡ b)
          → ΩEM+1→EM-gen {G = G} 3 b (p ∙ r)
           ≡ (ΩEM+1→EM-gen {G = G} 3 b p +[ 3 ]ₖ ΩEM+1→EM-gen {G = G} 3 b r))
          (ΩEM+1→EM-hom {G = G} 3) (sym h)

  private
    H = coHomGr 4 G (S₊ 4)
    module H = AbGroupStr (snd H)
    module HT = GroupTheory (AbGroup→Group H)

  opaque
    unit-zero : (n : ℕ) (x : coHom (suc n) G Unit) → x ≡ 0ₕ (suc n)
    unit-zero n x = sym (snd (isContr-Hⁿ⁺¹[Unit,G] {G = G} n) x)

    sphere-high-zero : (m : ℕ) (x : coHom (suc m + 4) G (S₊ 4))
      → x ≡ 0ₕ (suc m + 4)
    sphere-high-zero m x = sym (snd (isContr-Hᵐ⁺ⁿ[Sⁿ,G] G 3 m) x)

    sphere-three-zero : (x : coHom 3 G (S₊ 4)) → x ≡ 0ₕ 3
    sphere-three-zero x = isContr→isProp
      (isOfHLevelRetractFromIso 0
        (equivToIso (fst (Hⁿ[Sᵐ⁺ⁿ,G]≅0 G 2 0))) isContrUnit*) x (0ₕ 3)

    i-snd : (n : ℕ) (x : coHom n G M₄)
      → snd (fst (V.i n) x) ≡ coHomFun n incl x
    i-snd n = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

    i-shape : (n : ℕ) (x : coHom (suc n) G M₄)
      → fst (V.i (suc n)) x ≡ (0ₕ (suc n) , coHomFun (suc n) incl x)
    i-shape n x = ΣPathP (unit-zero n (fst (fst (V.i (suc n)) x)) , i-snd (suc n) x)

    Δ-shape : (u : coHom 4 G Unit) (v : fst H)
      → fst (V.Δ 4) (u , v) ≡ H.- (H._+_ v v)
    Δ-shape u v = cong₂ (_-ₕ_ {n = 4})
        (cong (coHomFun 4 (λ _ → tt)) (unit-zero 3 u)) (deg2-H⁴ v)
      ∙ zero-minus (H._+_ v v)
      where
      zero-minus : (x : fst H) → (0ₕ 4 -[ 4 ]ₕ x) ≡ H.- x
      zero-minus = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
        λ f → cong ST.∣_∣₂ (funExt λ a → lUnitₖ {G = G} 4 (-[ 4 ]ₖ f a))

    Δ-negative : (v : fst H) → fst (V.Δ 4) (0ₕ 4 , H.- v) ≡ H._+_ v v
    Δ-negative v = Δ-shape (0ₕ 4) (H.- v)
      ∙ cong H.-_ (IsGroupHom.presinv (snd (doubleHom H)) v)
      ∙ HT.invInv (H._+_ v v)

    restriction-two-torsion : (x : coHom 4 G M₄)
      → H._+_ (coHomFun 4 incl x) (coHomFun 4 incl x) ≡ 0ₕ 4
    restriction-two-torsion x =
      sym (HT.invInv (H._+_ (coHomFun 4 incl x) (coHomFun 4 incl x)))
      ∙ cong H.-_ (sym (Δ-shape (0ₕ 4) (coHomFun 4 incl x))
        ∙ cong (fst (V.Δ 4)) (sym (i-shape 3 x))
        ∙ V.Im-i⊂Ker-Δ 4 (fst (V.i 4) x) PT.∣ x , refl ∣₁)
      ∙ HT.inv1g

    restriction-injective : isInjective (coHomHom {G = G} 4 incl)
    restriction-injective x p = PT.rec (ST.squash₂ _ _)
      (λ { (y , e) → sym e ∙ cong (fst (V.d 3)) (sphere-three-zero y)
                                  ∙ IsGroupHom.pres1 (snd (V.d 3)) })
      (V.Ker-i⊂Im-d 3 x (i-shape 3 x ∙ cong (0ₕ 4 ,_) p))

    restriction-surjective-kernel : (x : fst H) → H._+_ x x ≡ 0ₕ 4
      → PT.∥ Σ[ y ∈ coHom 4 G M₄ ] coHomFun 4 incl y ≡ x ∥₁
    restriction-surjective-kernel x p = PT.map
      (λ { (y , e) → y , sym (i-snd 4 y) ∙ cong snd e })
      (V.Ker-Δ⊂Im-i 4 (0ₕ 4 , x)
        (Δ-shape (0ₕ 4) x ∙ cong H.-_ p ∙ HT.inv1g))

  restriction-kernel-hom : AbGroupHom (coHomGr 4 G M₄) (TwoTorsion H)
  fst restriction-kernel-hom x = coHomFun 4 incl x , restriction-two-torsion x
  snd restriction-kernel-hom = makeIsGroupHom λ x y →
    Σ≡Prop (λ _ → ST.squash₂ _ _) (IsGroupHom.pres· (snd (coHomHom 4 incl)) x y)

  opaque
    restriction-kernel-equiv : AbGroupEquiv (coHomGr 4 G M₄) (TwoTorsion H)
    restriction-kernel-equiv = BijectionIsoToGroupEquiv
      (bijIso restriction-kernel-hom
        (λ x p → restriction-injective x (cong fst p))
        (λ { (x , p) → PT.map (λ { (y , e) → y , Σ≡Prop (λ _ → ST.squash₂ _ _) e })
            (restriction-surjective-kernel x p) }))

  M3-H⁴ : AbGroupEquiv (coHomGr 4 G M₄) (TwoTorsion G)
  M3-H⁴ = compGroupEquiv restriction-kernel-equiv
    (twoTorsion-equiv (Hⁿ[Sⁿ,G]≅G G 3))

  opaque
    δ-surjective : isSurjective δ
    δ-surjective x = V.Ker-i⊂Im-d 4 x
      (i-shape 4 x ∙ cong (0ₕ 5 ,_) (sphere-high-zero 0 (coHomFun 5 incl x)))

    δ-kernel→double : (x : fst H) → isInKer δ x → isInIm (doubleHom H) x
    δ-kernel→double x p = PT.map
      (λ { ((u , v) , e) → H.- v ,
        IsGroupHom.presinv (snd (doubleHom H)) v ∙ sym (Δ-shape u v) ∙ e })
      (V.Ker-d⊂Im-Δ 4 x p)

    δ-double→kernel : (x : fst H) → isInIm (doubleHom H) x → isInKer δ x
    δ-double→kernel x p = V.Im-Δ⊂Ker-d 4 x
      (PT.map (λ { (v , e) → (0ₕ 4 , H.- v) , Δ-negative v ∙ e }) p)

    M3-H⁶-zero : (x : coHom 6 G M₄) → x ≡ 0ₕ 6
    M3-H⁶-zero x = PT.rec (ST.squash₂ _ _)
      (λ { (y , e) → sym e ∙ cong (fst (V.d 5)) (sphere-high-zero 0 y)
                                  ∙ IsGroupHom.pres1 (snd (V.d 5)) })
      (V.Ker-i⊂Im-d 5 x
        (i-shape 5 x ∙ cong (0ₕ 6 ,_) (sphere-high-zero 1 (coHomFun 6 incl x))))

  -- The boundary with its source identified with the coefficient group.
  δG : AbGroupHom G (coHomGr 5 G M₄)
  δG = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv (Hⁿ[Sⁿ,G]≅G G 3))) δ

  opaque
    δG-surjective : isSurjective δG
    δG-surjective x = PT.map
      (λ { (y , e) → fst (fst (Hⁿ[Sⁿ,G]≅G G 3)) y ,
        cong (fst δ) (retEq (fst (Hⁿ[Sⁿ,G]≅G G 3)) y) ∙ e })
      (δ-surjective x)

    δG-kernel→double : (x : fst G) → isInKer δG x → isInIm (doubleHom G) x
    δG-kernel→double x p = double-image-equiv (Hⁿ[Sⁿ,G]≅G G 3) x
      (δ-kernel→double (invEq (fst (Hⁿ[Sⁿ,G]≅G G 3)) x) p)

    δG-double→kernel : (x : fst G) → isInIm (doubleHom G) x → isInKer δG x
    δG-double→kernel x p = δ-double→kernel (invEq (fst (Hⁿ[Sⁿ,G]≅G G 3)) x)
      (double-image-inverse (Hⁿ[Sⁿ,G]≅G G 3) x p)

opaque
  twoTorsion-standard : (G : AbGroup ℓ) → AbGroupEquiv (TwoTorsion G) (G [ 2 ]ₜ)
  twoTorsion-standard G = isoToEquiv tiso , makeIsGroupHom (λ _ _ → Σ≡Prop pr refl)
    where
    module G = AbGroupStr (snd G)
    pr : (x : fst G) → isProp (fst (multₗHom G (pos 2)) x ≡ G.0g)
    pr x = G.is-set _ _
    adjust : (x : fst G) → fst (multₗHom G (pos 2)) x ≡ G._+_ x x
    adjust x = cong (G._+_ x) (G.+IdR x)
    tiso : Iso (fst (TwoTorsion G)) (fst (G [ 2 ]ₜ))
    fun tiso (x , p) = x , adjust x ∙ p
    inv tiso (x , p) = x , sym (adjust x) ∙ p
    sec tiso x = Σ≡Prop pr refl
    ret tiso x = Σ≡Prop (λ _ → G.is-set _ _) refl

  -- First isomorphism theorem, with image=kernel supplied in both directions.
  exact-quotient : {A B : AbGroup ℓ} (f : AbGroupHom A A) (d : AbGroupHom A B)
    → isSurjective d
    → ((x : fst A) → isInIm f x → isInKer d x)
    → ((x : fst A) → isInKer d x → isInIm f x)
    → AbGroupEquiv (A /Im f) B
  exact-quotient {A = A} {B = B} f d surj imker kerim =
    GroupIso→GroupEquiv
      (compGroupIso
        (Hom/Iso {G' = imNormalSubgroup f (AbGroupStr.+Comm (snd A))}
                 {H' = kerNormalSubgroup d} idGroupIso
          (λ a b → imker (AbGroupStr._+_ (snd A) a (AbGroupStr.-_ (snd A) b)))
          (λ a b → kerim (AbGroupStr._+_ (snd A) a (AbGroupStr.-_ (snd A) b))))
        (compGroupIso (invGroupIso (isoThm1 d)) (surjImIso d surj)))

  mult-two-image→double : (G : AbGroup ℓ) (x : fst G)
    → isInIm (multₗHom G (pos 2)) x → isInIm (doubleHom G) x
  mult-two-image→double G x = PT.map λ { (y , p) → y ,
    sym (cong (AbGroupStr._+_ (snd G) y) (AbGroupStr.+IdR (snd G) y)) ∙ p }

  double-image→mult-two : (G : AbGroup ℓ) (x : fst G)
    → isInIm (doubleHom G) x → isInIm (multₗHom G (pos 2)) x
  double-image→mult-two G x = PT.map λ { (y , p) → y ,
    cong (AbGroupStr._+_ (snd G) y) (AbGroupStr.+IdR (snd G) y) ∙ p }

M3-H⁵ : (G : AbGroup ℓ) → AbGroupEquiv (coHomGr 5 G M₄) (G /^ 2)
M3-H⁵ G = invGroupEquiv (exact-quotient (multₗHom G (pos 2)) (δG G)
  (δG-surjective G)
  (λ x p → δG-double→kernel G x (mult-two-image→double G x p))
  (λ x p → double-image→mult-two G x (δG-kernel→double G x p)))

opaque
  M3-ℤ-H⁴-zero : (x : coHom 4 ℤAbGroup M₄) → x ≡ 0ₕ 4
  M3-ℤ-H⁴-zero x = isContr→isProp
    (isOfHLevelRetractFromIso 0 (equivToIso (fst
      (compGroupEquiv (M3-H⁴ ℤAbGroup) (twoTorsion-standard ℤAbGroup))))
      (ℤTorsion 1)) x (0ₕ 4)

  M3-ℤ-H⁵ : AbGroupEquiv (coHomGr 5 ℤAbGroup M₄) ℤ/2
  M3-ℤ-H⁵ = compGroupEquiv (M3-H⁵ ℤAbGroup)
    (GroupIso→GroupEquiv (ℤ/imIso (multₗHom ℤAbGroup (pos 2))))

opaque
  pointed-class-equal : {A : Pointed ℓA} {Y : Pointed ℓB}
    → isConnected 5 (typ Y) → (f g : A →∙ Y)
    → fst f ≡ fst g → ST.∣ f ∣₂ ≡ ST.∣ g ∣₂
  pointed-class-equal {A = A} {Y = Y} connected f g h =
    J (λ g h → (p : g (pt A) ≡ pt Y)
      → ST.∣ f ∣₂ ≡ ST.∣ (g , p) ∣₂)
      (λ p → PT.rec (ST.squash₂ _ _) (cong ST.∣_∣₂)
        (pointing-irrelevant {A = A} {Y = Y} connected (fst f) (snd f) p)) h (snd g)

  M2′-restriction : (Y : Pointed ℓ) → isConnected 5 (typ Y)
    → (g : M₄∙ →∙ Y)
    → ·π' 3 ST.∣ g ∘∙ incl∙ ∣₂ ST.∣ g ∘∙ incl∙ ∣₂ ≡ 1π' 4
  M2′-restriction Y connected g = sym (deg2-precompose Y (g ∘∙ incl∙))
    ∙ pointed-class-equal connected ((g ∘∙ incl∙) ∘∙ deg2∙) (const∙ (S₊∙ 4) Y)
      (funExt λ a → sym (cong (fst g) (push a)) ∙ snd g)

-- Coefficient change is postcomposition with the library's EM functor.
coeffMap : {G : AbGroup ℓ} {H : AbGroup ℓ'} {A : Type ℓA}
  → (n : ℕ) → AbGroupHom G H → coHom n G A → coHom n H A
coeffMap n φ = ST.map (inducedFun-EM φ n ∘_)

coeffHom : {G : AbGroup ℓ} {H : AbGroup ℓ'} (A : Type ℓA)
  → (n : ℕ) → AbGroupHom G H → AbGroupHom (coHomGr n G A) (coHomGr n H A)
fst (coeffHom A n φ) = coeffMap n φ
snd (coeffHom A n φ) = makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (ST.squash₂ _ _))
    λ f g → cong ST.∣_∣₂ (funExt λ a → inducedFun-EM-pres+ₖ φ n (f a) (g a)))

opaque
  M4-pullback : {G : AbGroup ℓ} {H : AbGroup ℓ'}
    {A : Type ℓA} {B : Type ℓB} (φ : AbGroupHom G H) (n : ℕ)
    (f : A → B) (x : coHom n G B)
    → coeffMap n φ (coHomFun n f x) ≡ coHomFun n f (coeffMap n φ x)
  M4-pullback φ n f = ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _)) (λ _ → refl)

  M4-δ : {G : AbGroup ℓ} {H : AbGroup ℓ'} (φ : AbGroupHom G H)
    (x : coHom 4 G (S₊ 4))
    → coeffMap 5 φ (fst (δ G) x) ≡ fst (δ H) (coeffMap 4 φ x)
  M4-δ {G = G} {H = H} φ =
    ST.elim (λ _ → isProp→isSet (ST.squash₂ _ _))
      λ f → cong ST.∣_∣₂ (funExt λ
        { (inl _) → refl
        ; (inr _) → refl
        ; (push a i) j → EMFun-EM→ΩEM+1 {G = G} {H = H} {ϕ = φ} 4 (f a) (~ j) i })

-- Explicit, coefficient-natural representatives of sphere cohomology.
sphereEM : (G : AbGroup ℓ) (n : ℕ) → fst G → S₊ (suc n) → EM G (suc n)
sphereEM G zero g base = 0ₖ {G = G} 1
sphereEM G zero g (loop i) = emloop g i
sphereEM G (suc n) g north = 0ₖ {G = G} (suc (suc n))
sphereEM G (suc n) g south = 0ₖ {G = G} (suc (suc n))
sphereEM G (suc n) g (merid a i) = EM→ΩEM+1 {G = G} (suc n) (sphereEM G n g a) i

sphereClass : (G : AbGroup ℓ) (n : ℕ) → fst G → coHom (suc n) G (S₊ (suc n))
sphereClass G n g = ST.∣ sphereEM G n g ∣₂

sphere-coeff-equiv : (G : AbGroup ℓ) (n : ℕ)
  → AbGroupEquiv G (coHomGr (suc n) G (S₊ (suc n)))
sphere-coeff-equiv G zero = invGroupEquiv (H¹[S¹,G]≅G G)
sphere-coeff-equiv G (suc n) = compGroupEquiv (sphere-coeff-equiv G n)
  (Hⁿ[Sⁿ,G]≅Hⁿ⁺¹[Sⁿ⁺¹,G] G n)

opaque
  sphere-coeff-map : (G : AbGroup ℓ) (n : ℕ) (g : fst G)
    → fst (fst (sphere-coeff-equiv G n)) g ≡ sphereClass G n g
  sphere-coeff-map G zero g = cong ST.∣_∣₂ (funExt λ { base → refl ; (loop i) → refl })
  sphere-coeff-map G (suc n) g = cong (HⁿSⁿ↑ G n) (sphere-coeff-map G n g)
    ∙ cong ST.∣_∣₂ (funExt λ { north → refl ; south → refl ; (merid a i) → refl })

  sphereEM-natural : {G : AbGroup ℓ} {H : AbGroup ℓ'}
    (φ : AbGroupHom G H) (n : ℕ) (g : fst G) (a : S₊ (suc n))
    → inducedFun-EM φ (suc n) (sphereEM G n g a) ≡ sphereEM H n (fst φ g) a
  sphereEM-natural φ zero g base = refl
  sphereEM-natural φ zero g (loop i) = refl
  sphereEM-natural φ (suc n) g north = refl
  sphereEM-natural φ (suc n) g south = refl
  sphereEM-natural {G = G} {H = H} φ (suc n) g (merid a i) j =
    (sym (EMFun-EM→ΩEM+1 {G = G} {H = H} {ϕ = φ} (suc n) (sphereEM G n g a))
      ∙ cong (EM→ΩEM+1 {G = H} (suc n)) (sphereEM-natural φ n g a)) j i

  sphereClass-natural : {G : AbGroup ℓ} {H : AbGroup ℓ'}
    (φ : AbGroupHom G H) (n : ℕ) (g : fst G)
    → coeffMap (suc n) φ (sphereClass G n g) ≡ sphereClass H n (fst φ g)
  sphereClass-natural φ n g = cong ST.∣_∣₂ (funExt (sphereEM-natural φ n g))

  sphereClass-add : (G : AbGroup ℓ) (n : ℕ) (g h : fst G)
    → sphereClass G n (AbGroupStr._+_ (snd G) g h)
     ≡ (sphereClass G n g +[ suc n ]ₕ sphereClass G n h)
  sphereClass-add G n g h = sym (sphere-coeff-map G n (AbGroupStr._+_ (snd G) g h))
    ∙ IsGroupHom.pres· (snd (sphere-coeff-equiv G n)) g h
    ∙ cong₂ (_+ₕ_ {n = suc n}) (sphere-coeff-map G n g) (sphere-coeff-map G n h)

boundary-values : (G : AbGroup ℓ) → AbGroupHom G (coHomGr 5 G M₄)
fst (boundary-values G) g = fst (δ G) (sphereClass G 3 g)
snd (boundary-values G) = makeIsGroupHom λ g h →
  cong (fst (δ G)) (sphereClass-add G 3 g h)
  ∙ IsGroupHom.pres· (snd (δ G)) (sphereClass G 3 g) (sphereClass G 3 h)

opaque
  boundary-values-surjective : (G : AbGroup ℓ) → isSurjective (boundary-values G)
  boundary-values-surjective G x = PT.map
    (λ { (y , p) → invEq (fst (sphere-coeff-equiv G 3)) y ,
      cong (fst (δ G))
        (sym (sphere-coeff-map G 3 (invEq (fst (sphere-coeff-equiv G 3)) y))
        ∙ secEq (fst (sphere-coeff-equiv G 3)) y) ∙ p })
    (δ-surjective G x)

  boundary-values-natural : {G : AbGroup ℓ} {H : AbGroup ℓ'}
    (φ : AbGroupHom G H) (g : fst G)
    → coeffMap 5 φ (fst (boundary-values G) g) ≡ fst (boundary-values H) (fst φ g)
  boundary-values-natural {G = G} {H = H} φ g = M4-δ φ (sphereClass G 3 g)
    ∙ cong (fst (δ H)) (sphereClass-natural φ 3 g)

-- The integral fundamental Moore cohomology class.
u : coHom 5 ℤAbGroup M₄
u = fst (boundary-values ℤAbGroup) (pos 1)

integer-coefficient : (G : AbGroup ℓ) → fst G → AbGroupHom ℤAbGroup G
fst (integer-coefficient G g) n = n ℤ[ AbGroup→Group G ]· g
snd (integer-coefficient G g) = makeIsGroupHom (distrℤ· (AbGroup→Group G) g)

opaque
  integer-coefficient-one : (G : AbGroup ℓ) (g : fst G)
    → fst (integer-coefficient G g) (pos 1) ≡ g
  integer-coefficient-one G g = AbGroupStr.+IdR (snd G) g

  u-generates : (x : coHom 5 ℤAbGroup M₄)
    → PT.∥ Σ[ n ∈ ℤ ] (n ℤ[ AbGroup→Group (coHomGr 5 ℤAbGroup M₄) ]· u) ≡ x ∥₁
  u-generates x = PT.map
    (λ { (n , p) → n ,
      sym (homPresℤ· (boundary-values ℤAbGroup) (pos 1) n)
      ∙ cong (fst (boundary-values ℤAbGroup)) (rUnitℤ·ℤ n) ∙ p })
    (boundary-values-surjective ℤAbGroup x)

  -- Every class is a coefficient image of the single integral generator.
  M4-coefficient-generated : (G : AbGroup ℓ) (x : coHom 5 G M₄)
    → PT.∥ Σ[ φ ∈ AbGroupHom ℤAbGroup G ] coeffMap 5 φ u ≡ x ∥₁
  M4-coefficient-generated G x = PT.map
    (λ { (g , p) → integer-coefficient G g ,
      boundary-values-natural (integer-coefficient G g) (pos 1)
      ∙ cong (fst (boundary-values G)) (integer-coefficient-one G g) ∙ p })
    (boundary-values-surjective G x)
