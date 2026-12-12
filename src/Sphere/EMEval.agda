{-# OPTIONS --safe --lossy-unification #-}
module Sphere.EMEval where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties
open import Cubical.Algebra.AbGroup.Base
open import Cubical.Homotopy.Loopspace
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.Properties using (connectedFun→π'Equiv)
open import Cubical.Homotopy.EilenbergMacLane.Base as EM
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.HITs.Sn
open import Cubical.HITs.S1 using (base; loop)
open import Cubical.HITs.Susp
import Cubical.HITs.SetTruncation as ST
open ST using (∥_∥₂; ∣_∣₂; squash₂)
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.Sn using
  (Hⁿ[Sⁿ,G]≅G; HⁿSⁿ↓; SⁿFun; Sⁿ-connElim; S¹-connElim)
open import Sphere.EMDetect
open import Sphere.EMHom using ()

private
  variable ℓ ℓ' : Level

-- The index m here denotes positive degree suc m.
sphere-value : (A : AbGroup ℓ) (m : ℕ)
  → coHom (suc m) A (S₊ (suc m)) → fst A
sphere-value A m = fst (fst (Hⁿ[Sⁿ,G]≅G A m))

-- Primary evaluation uses sphere-map coordinates, as in π'Gr.
ev : (n : ℕ) (X : Pointed ℓ) (A : AbGroup ℓ')
  → coHom (2 + n) A (typ X) → fst (π'Gr (suc n) X) → fst A
ev n X A c = ST.rec (AbGroupStr.is-set (snd A))
  (λ a → sphere-value A (suc n) (coHomFun {G = A} (2 + n) (fst a) c))

opaque
  -- Changing the base of the generalized loop decoder.
  decode-conjugate : (A : AbGroup ℓ) (m : ℕ)
    {x y : EM A (suc m)} (p : x ≡ y) (q : x ≡ x)
    → ΩEM+1→EM-gen {G = A} m x q
     ≡ ΩEM+1→EM-gen {G = A} m y (sym p ∙∙ q ∙∙ p)
  decode-conjugate A m {x = x} =
    J (λ y p → (q : x ≡ x) → ΩEM+1→EM-gen {G = A} m x q
      ≡ ΩEM+1→EM-gen {G = A} m y (sym p ∙∙ q ∙∙ p))
      (λ q → cong (ΩEM+1→EM-gen {G = A} m x) (rUnit q))

  sphere-lower : (A : AbGroup ℓ) (n : ℕ) (b : EM A (2 + n))
    (a : S₊∙ (2 + n) →∙ (EM A (2 + n) , b))
    → HⁿSⁿ↓ A n ∣ fst a ∣₂
     ≡ ∣ (λ x → ΩEM+1→EM-gen {G = A} (suc n) b
          (fst (fromSusp→toΩ {A = S₊∙ (suc n)} a) x)) ∣₂
  sphere-lower A n b a = cong ∣_∣₂ (funExt λ x →
    decode-conjugate A (suc n) (snd a)
      (cong (fst a) (toSusp (S₊∙ (suc n)) x)))

  sphere-pinch-add : (A : AbGroup ℓ) (n : ℕ) (b : EM A (2 + n))
    (a a' : S₊∙ (2 + n) →∙ (EM A (2 + n) , b))
    → sphere-value A (suc n) ∣ fst (∙Π a a') ∣₂
     ≡ AbGroupStr._+_ (snd A)
         (sphere-value A (suc n) ∣ fst a ∣₂)
         (sphere-value A (suc n) ∣ fst a' ∣₂)
  sphere-pinch-add A n b a a' =
    cong (sphere-value A n) (sphere-lower A n b (∙Π a a'))
    ∙ cong (sphere-value A n) (cong ∣_∣₂ (funExt λ x →
        cong (ΩEM+1→EM-gen {G = A} (suc n) b) (·Suspσ' a a' x)
        ∙ ΩEM+1→EM-gen-hom {G = A} (suc n) b
            (fst (fromSusp→toΩ a) x) (fst (fromSusp→toΩ a') x)))
    ∙ IsGroupHom.pres· (snd (Hⁿ[Sⁿ,G]≅G A n)) _ _
    ∙ cong₂ (AbGroupStr._+_ (snd A))
        (cong (sphere-value A n) (sym (sphere-lower A n b a)))
        (cong (sphere-value A n) (sym (sphere-lower A n b a')))

-- Evaluation on an EM sphere is a homomorphism for the pinch product,
-- not just for pointwise addition of cohomology classes.
sphere-hom : (A : AbGroup ℓ) (n : ℕ) (b : EM A (2 + n))
  → GroupHom (π'Gr (suc n) (EM A (2 + n) , b)) (AbGroup→Group A)
sphere-hom A n b .fst = ST.rec (AbGroupStr.is-set (snd A))
  (λ a → sphere-value A (suc n) ∣ fst a ∣₂)
sphere-hom A n b .snd = makeIsGroupHom
  (ST.elim2 (λ _ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
    (sphere-pinch-add A n b))

opaque
  ev-is-hom : (n : ℕ) (X : Pointed ℓ) (A : AbGroup ℓ')
    (c : coHom (2 + n) A (typ X))
    → IsGroupHom (snd (π'Gr (suc n) X)) (ev n X A c)
        (snd (AbGroup→Group A))
  ev-is-hom n X A = ST.elim
    (λ c → isProp→isSet (isPropIsGroupHom _ _)) represented
    where
    represented : (f : typ X → EM A (2 + n))
      → IsGroupHom (snd (π'Gr (suc n) X)) (ev n X A ∣ f ∣₂)
          (snd (AbGroup→Group A))
    represented f = subst
      (λ v → IsGroupHom (snd (π'Gr (suc n) X)) v (snd (AbGroup→Group A)))
      (funExt (ST.elim
        (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _)) (λ _ → refl)))
      (snd (compGroupHom
        (π'∘∙Hom {A = X} {B = EM A (2 + n) , f (pt X)} (suc n) (f , refl))
        (sphere-hom A n (f (pt X)))))

ev-hom : (n : ℕ) (X : Pointed ℓ) (A : AbGroup ℓ')
  → coHom (2 + n) A (typ X)
  → GroupHom (π'Gr (suc n) X) (AbGroup→Group A)
ev-hom n X A c = ev n X A c , ev-is-hom n X A c

-- Explicit conversion to the iterated-loop coordinates used by EMDetect.
ev-loop-hom : (n : ℕ) (X : Pointed ℓ) (A : AbGroup ℓ')
  → coHom (2 + n) A (typ X)
  → GroupHom (πGr (suc n) X) (AbGroup→Group A)
ev-loop-hom n X A c = compGroupHom
  (GroupIso→GroupHom (invGroupIso (π'Gr≅πGr (suc n) X)))
  (ev-hom n X A c)

opaque
  pullback-representative : (n : ℕ) (X : Pointed ℓ) (Y : Pointed ℓ')
    (A : AbGroup ℓ) (h : Y →∙ X) (c : coHom (2 + n) A (typ X))
    (β : S₊∙ (2 + n) →∙ Y)
    → ev n Y A (coHomFun {G = A} (2 + n) (fst h) c) ∣ β ∣₂
     ≡ ev n X A c ∣ h ∘∙ β ∣₂
  pullback-representative n X Y A h =
    ST.elim (λ _ → isSetΠ λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
      (λ _ _ → refl)

  pullback : (n : ℕ) (X : Pointed ℓ) (Y : Pointed ℓ')
    (A : AbGroup ℓ) (h : Y →∙ X) (c : coHom (2 + n) A (typ X))
    (β : fst (π'Gr (suc n) Y))
    → ev n Y A (coHomFun {G = A} (2 + n) (fst h) c) β
     ≡ ev n X A c (fst (π'∘∙Hom (suc n) h) β)
  pullback n X Y A h c = ST.elim
    (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
    (pullback-representative n X Y A h c)

-- Change of coefficients is exactly postcomposition with inducedFun-EM.
coeff-map : (G : AbGroup ℓ) (A : AbGroup ℓ') (d : ℕ)
  → AbGroupHom G A → {Z : Type ℓ} → coHom d G Z → coHom d A Z
coeff-map G A d φ = ST.map (inducedFun-EM φ d ∘_)

opaque
  decode-coeff : (G : AbGroup ℓ) (A : AbGroup ℓ')
    (φ : AbGroupHom G A) (m : ℕ)
    (p : 0ₖ {G = G} (suc m) ≡ 0ₖ {G = G} (suc m))
    → ΩEM+1→EM-gen {G = A} m (inducedFun-EM φ (suc m) (0ₖ {G = G} (suc m)))
        (cong (inducedFun-EM φ (suc m)) p)
     ≡ inducedFun-EM φ m (ΩEM+1→EM {G = G} m p)
  decode-coeff G A φ zero p =
    cong (ΩEM+1→EM {G = A} 0)
      (cong (cong (inducedFun-EM φ 1))
          (sym (Iso.sec (Iso-EM-ΩEM+1 {G = G} 0) p))
        ∙ sym (EMFun-EM→ΩEM+1 {ϕ = φ} 0 (ΩEM+1→EM {G = G} 0 p)))
      ∙ Iso.ret (Iso-EM-ΩEM+1 {G = A} 0)
          (inducedFun-EM φ 0 (ΩEM+1→EM {G = G} 0 p))
  decode-coeff G A φ (suc n) p =
    cong (ΩEM+1→EM {G = A} (suc n))
      (cong (cong (inducedFun-EM φ (2 + n)))
          (sym (Iso.sec (Iso-EM-ΩEM+1 {G = G} (suc n)) p))
        ∙ sym (EMFun-EM→ΩEM+1 {ϕ = φ} (suc n)
            (ΩEM+1→EM {G = G} (suc n) p)))
      ∙ Iso.ret (Iso-EM-ΩEM+1 {G = A} (suc n))
          (inducedFun-EM φ (suc n) (ΩEM+1→EM {G = G} (suc n) p))

  -- Naturality of the actual library sphere-cohomology identification.
  sphere-coeff-nat : (G : AbGroup ℓ) (A : AbGroup ℓ')
    (φ : AbGroupHom G A) (m : ℕ)
    (c : coHom (suc m) G (S₊ (suc m)))
    → sphere-value A m (ST.map (inducedFun-EM φ (suc m) ∘_) c)
     ≡ fst φ (sphere-value G m c)
  sphere-coeff-nat G A φ zero = ST.elim
    (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
    (S¹-connElim (isConnectedEM {G' = G} 1)
      (λ _ → AbGroupStr.is-set (snd A) _ _) (0ₖ {G = G} 1)
      (decode-coeff G A φ 0))
  sphere-coeff-nat G A φ (suc n) = ST.elim
    (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
    (Sⁿ-connElim n (connected₂ (suc n) (isConnectedEM {G' = G} (2 + n)))
      (λ _ → AbGroupStr.is-set (snd A) _ _) (0ₖ {G = G} (2 + n))
      (λ p →
        cong (sphere-value A n) (cong ∣_∣₂ (funExt λ x →
          decode-coeff G A φ (suc n)
            (cong (SⁿFun n (0ₖ {G = G} (2 + n)) p)
              (toSusp (S₊∙ (suc n)) x))))
        ∙ sphere-coeff-nat G A φ n
            (HⁿSⁿ↓ G n ∣ SⁿFun n (0ₖ {G = G} (2 + n)) p ∣₂)))

  coeff-nat-class : (n : ℕ) (X : Pointed ℓ)
    (G : AbGroup ℓ) (A : AbGroup ℓ') (φ : AbGroupHom G A)
    (c : coHom (2 + n) G (typ X)) (α : fst (π'Gr (suc n) X))
    → ev n X A (coeff-map G A (2 + n) φ c) α
     ≡ fst φ (ev n X G c α)
  coeff-nat-class n X G A φ = ST.elim
    (λ _ → isSetΠ λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
    (λ f → ST.elim (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _))
      (λ a → sphere-coeff-nat G A φ (suc n) ∣ f ∘ fst a ∣₂))

  coeff-nat : (n : ℕ) (X : Pointed ℓ)
    (G : AbGroup ℓ) (A : AbGroup ℓ') (φ : AbGroupHom G A)
    (f : X →∙ EM∙ G (2 + n)) (α : fst (π'Gr (suc n) X))
    → ev n X A (coeff-map G A (2 + n) φ ∣ fst f ∣₂) α
     ≡ fst φ (ev n X G ∣ fst f ∣₂ α)
  coeff-nat n X G A φ f = coeff-nat-class n X G A φ ∣ fst f ∣₂

opaque
  sphere-is-equiv : (A : AbGroup ℓ) (n : ℕ)
    → isEquiv (fst (sphere-hom A n (0ₖ {G = A} (2 + n))))
  sphere-is-equiv A n = subst isEquiv
    (funExt (ST.elim
      (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _)) (λ _ → refl)))
    (snd (compEquiv
      (invEquiv (fst (coHom≅coHomRed (suc n) A (S₊∙ (2 + n)))))
      (fst (Hⁿ[Sⁿ,G]≅G A (suc n)))))

-- Actual sphere evaluation, with no unproved choice of orientation.
sphere-equiv : (A : AbGroup ℓ) (n : ℕ)
  → GroupEquiv (π'Gr (suc n) (EM∙ A (2 + n))) (AbGroup→Group A)
sphere-equiv A n .fst = fst (sphere-hom A n (0ₖ {G = A} (2 + n)))
  , sphere-is-equiv A n
sphere-equiv A n .snd = snd (sphere-hom A n (0ₖ {G = A} (2 + n)))

opaque
  sphere-loop-natural : (m : ℕ) {X : Pointed ℓ} {Y : Pointed ℓ'}
    (f : X →∙ Y) (a : S₊∙ (suc m) →∙ X)
    → SphereMap→Ω (suc m) (f ∘∙ a)
     ≡ fst (Ω^→ (suc m) f) (SphereMap→Ω (suc m) a)
  sphere-loop-natural m {X = X} {Y = Y} f a =
    isoFunInjective (IsoΩSphereMap {A = Y} (suc m)) _ _
      (Iso.sec (IsoΩSphereMap {A = Y} (suc m)) (f ∘∙ a)
       ∙ cong (f ∘∙_) (sym (Iso.sec (IsoΩSphereMap {A = X} (suc m)) a))
       ∙ funExt⁻ (cong fst (Ω^→≈post∘∙ m f)) (SphereMap→Ω (suc m) a))

  π-sphere-natural : (m : ℕ) {X : Pointed ℓ} {Y : Pointed ℓ'}
    (f : X →∙ Y) (α : fst (π'Gr m X))
    → Iso.fun (fst (π'Gr≅πGr m Y)) (fst (π'∘∙Hom m f) α)
     ≡ fst (πHom m f) (Iso.fun (fst (π'Gr≅πGr m X)) α)
  π-sphere-natural m f = ST.elim (λ _ → isProp→isSet (squash₂ _ _))
    (λ a → cong ∣_∣₂ (sphere-loop-natural m f a))

-- The displayed automorphism absorbs the orientation convention of the
-- library's sphere-to-loop comparison. No assertion that it is identity.
EM-eval-loop-equiv : (A : AbGroup ℓ) (n : ℕ)
  → GroupEquiv (πGr (suc n) (EM∙ A (2 + n))) (AbGroup→Group A)
EM-eval-loop-equiv A n = compGroupEquiv
  (GroupIso→GroupEquiv (invGroupIso (π'Gr≅πGr (suc n) (EM∙ A (2 + n)))))
  (sphere-equiv A n)

eval-orientation : (A : AbGroup ℓ) (n : ℕ) → AbGroupEquiv A A
eval-orientation A n = compGroupEquiv
  (GroupIso→GroupEquiv (invGroupIso (EM-π-canonical A (suc n))))
  (EM-eval-loop-equiv A n)

opaque
  -- Compatibility in the allowed automorphism form: σ ∘ canonical ∘ π(f).
  eval-π-compatible : (n : ℕ) (X : Pointed ℓ) (A : AbGroup ℓ')
    (f : X →∙ EM∙ A (2 + n)) (α : fst (π'Gr (suc n) X))
    → ev n X A ∣ fst f ∣₂ α
     ≡ fst (fst (eval-orientation A n))
         (Iso.fun (fst (EM-π-canonical A (suc n)))
           (fst (πHom (suc n) f)
             (Iso.fun (fst (π'Gr≅πGr (suc n) X)) α)))
  eval-π-compatible n X A f α = represented α
    ∙ cong (fst (fst (sphere-equiv A n)))
        (sym (Iso.ret (fst (π'Gr≅πGr (suc n) (EM∙ A (2 + n))))
          (fst (π'∘∙Hom (suc n) f) α)))
    ∙ cong (fst (fst (EM-eval-loop-equiv A n))) (π-sphere-natural (suc n) f α)
    ∙ cong (fst (fst (EM-eval-loop-equiv A n)))
        (sym (Iso.ret (fst (EM-π-canonical A (suc n)))
          (fst (πHom (suc n) f) (Iso.fun (fst (π'Gr≅πGr (suc n) X)) α))))
    where
    represented : (α : fst (π'Gr (suc n) X))
      → ev n X A ∣ fst f ∣₂ α
       ≡ fst (fst (sphere-equiv A n)) (fst (π'∘∙Hom (suc n) f) α)
    represented = ST.elim
      (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _)) (λ _ → refl)

  detect-π'-equiv : (n : ℕ) (X : Pointed ℓ)
    (cX : isConnected (3 + n) (typ X))
    → isEquiv (fst (π'∘∙Hom (suc n) (detect-map n X cX)))
  detect-π'-equiv n X cX = snd (fst
    (connectedFun→π'Equiv (suc n) (detect-map n X cX)
      (Detection.detect-map-connected n X cX)))

  detect-evaluation-is-equiv : (n : ℕ) (X : Pointed ℓ)
    (cX : isConnected (3 + n) (typ X))
    → isEquiv (ev n X (P n X) ∣ fst (detect-map n X cX) ∣₂)
  detect-evaluation-is-equiv n X cX = subst isEquiv
    (funExt (ST.elim
      (λ _ → isProp→isSet (AbGroupStr.is-set (snd (P n X)) _ _)) (λ _ → refl)))
    (snd (compEquiv
      (fst (π'∘∙Hom (suc n) (detect-map n X cX)) , detect-π'-equiv n X cX)
      (fst (sphere-equiv (P n X) n))))

detect-evaluation-equiv : (n : ℕ) (X : Pointed ℓ)
  (cX : isConnected (3 + n) (typ X))
  → GroupEquiv (π'Gr (suc n) X) (AbGroup→Group (P n X))
detect-evaluation-equiv n X cX .fst =
  ev n X (P n X) ∣ fst (detect-map n X cX) ∣₂
  , detect-evaluation-is-equiv n X cX
detect-evaluation-equiv n X cX .snd =
  snd (ev-hom n X (P n X) ∣ fst (detect-map n X cX) ∣₂)

-- The paper construction, using the actual evaluation automorphism of P.
module Realise (n : ℕ) (X : Pointed ℓ)
  (cX : isConnected (3 + n) (typ X)) (A : AbGroup ℓ')
  (ψ : GroupHom (π'Gr (suc n) X) (AbGroup→Group A)) where

  private
    θ = detect-evaluation-equiv n X cX

    φ : AbGroupHom (P n X) A
    φ = compGroupHom (GroupEquiv→GroupHom (invGroupEquiv θ)) ψ

  realise-class : coHom (2 + n) A (typ X)
  realise-class = coeff-map (P n X) A (2 + n) φ ∣ fst (detect-map n X cX) ∣₂

  opaque
    realise-evaluation : (α : fst (π'Gr (suc n) X))
      → ev n X A realise-class α ≡ fst ψ α
    realise-evaluation α = coeff-nat n X (P n X) A φ (detect-map n X cX) α
      ∙ cong (fst ψ) (retEq (fst θ) α)

open Realise public using (realise-class; realise-evaluation)

-- E3 in sphere coordinates; the witness is merely asserted in this API.
eval-surj : (n : ℕ) (X : Pointed ℓ)
  → isConnected (3 + n) (typ X) → (A : AbGroup ℓ')
  → (ψ : GroupHom (π'Gr (suc n) X) (AbGroup→Group A))
  → PT.∥ Σ[ c ∈ coHom (2 + n) A (typ X) ] (ev n X A c ≡ fst ψ) ∥₁
eval-surj n X cX A ψ = PT.∣ realise-class n X cX A ψ
  , funExt (realise-evaluation n X cX A ψ) ∣₁

-- E3 in the original iterated-loop coordinates of P n X.
eval-surj-loop : (n : ℕ) (X : Pointed ℓ)
  → isConnected (3 + n) (typ X) → (A : AbGroup ℓ')
  → (ψ : GroupHom (πGr (suc n) X) (AbGroup→Group A))
  → PT.∥ Σ[ c ∈ coHom (2 + n) A (typ X) ]
       (fst (ev-loop-hom n X A c) ≡ fst ψ) ∥₁
eval-surj-loop n X cX A ψ = PT.map
  (λ { (c , p) → c , funExt λ α →
    funExt⁻ p (Iso.inv (fst (π'Gr≅πGr (suc n) X)) α)
    ∙ cong (fst ψ) (Iso.sec (fst (π'Gr≅πGr (suc n) X)) α) })
  (eval-surj n X cX A
    (compGroupHom (GroupIso→GroupHom (π'Gr≅πGr (suc n) X)) ψ))

-- E4: isConnected 5 is the library's formulation of 3-connectedness.
ev₄ : (X : Pointed ℓ) (A : AbGroup ℓ')
  → coHom 4 A (typ X) → fst (π'Gr 3 X) → fst A
ev₄ = ev 2

ev-hom₄ : (X : Pointed ℓ) (A : AbGroup ℓ')
  → coHom 4 A (typ X) → GroupHom (π'Gr 3 X) (AbGroup→Group A)
ev-hom₄ = ev-hom 2

eval-surj₄ : (X : Pointed ℓ) → isConnected 5 (typ X) → (A : AbGroup ℓ')
  → (ψ : GroupHom (π'Gr 3 X) (AbGroup→Group A))
  → PT.∥ Σ[ c ∈ coHom 4 A (typ X) ] (ev₄ X A c ≡ fst ψ) ∥₁
eval-surj₄ = eval-surj 2

pullback₄-representative : (X : Pointed ℓ) (Y : Pointed ℓ') (A : AbGroup ℓ)
  (h : Y →∙ X) (c : coHom 4 A (typ X)) (β : S₊∙ 4 →∙ Y)
  → ev₄ Y A (coHomFun {G = A} 4 (fst h) c) ∣ β ∣₂
   ≡ ev₄ X A c ∣ h ∘∙ β ∣₂
pullback₄-representative = pullback-representative 2

pullback₄ : (X : Pointed ℓ) (Y : Pointed ℓ') (A : AbGroup ℓ)
  (h : Y →∙ X) (c : coHom 4 A (typ X)) (β : fst (π'Gr 3 Y))
  → ev₄ Y A (coHomFun {G = A} 4 (fst h) c) β
   ≡ ev₄ X A c (fst (π'∘∙Hom 3 h) β)
pullback₄ = pullback 2

opaque
  ev-id-value-general : (n : ℕ) (A : AbGroup ℓ)
    (c : coHom (2 + n) A (S₊ (2 + n)))
    → ev n (S₊∙ (2 + n)) A c ∣ idfun∙ (S₊∙ (2 + n)) ∣₂
     ≡ sphere-value A (suc n) c
  ev-id-value-general n A = ST.elim
    (λ _ → isProp→isSet (AbGroupStr.is-set (snd A) _ _)) (λ _ → refl)

  ev-id-is-equiv-general : (n : ℕ) (A : AbGroup ℓ)
    → isEquiv {A = coHom (2 + n) A (S₊ (2 + n))} {B = fst A}
        (λ c → ev n (S₊∙ (2 + n)) A c ∣ idfun∙ (S₊∙ (2 + n)) ∣₂)
  ev-id-is-equiv-general n A = subst isEquiv (sym (funExt (ev-id-value-general n A)))
    (snd (fst (Hⁿ[Sⁿ,G]≅G A (suc n))))

  ev-id-is-hom-general : (n : ℕ) (A : AbGroup ℓ)
    → IsGroupHom (snd (AbGroup→Group (coHomGr (2 + n) A (S₊ (2 + n)))))
        (λ c → ev n (S₊∙ (2 + n)) A c ∣ idfun∙ (S₊∙ (2 + n)) ∣₂)
        (snd (AbGroup→Group A))
  ev-id-is-hom-general n A = subst
    (λ v → IsGroupHom (snd (AbGroup→Group (coHomGr (2 + n) A (S₊ (2 + n))))) v
      (snd (AbGroup→Group A)))
    (sym (funExt (ev-id-value-general n A))) (snd (Hⁿ[Sⁿ,G]≅G A (suc n)))

ev-id-equiv : (A : AbGroup ℓ) → AbGroupEquiv (coHomGr 4 A (S₊ 4)) A
ev-id-equiv A .fst = (λ c → ev₄ (S₊∙ 4) A c ∣ idfun∙ (S₊∙ 4) ∣₂)
  , ev-id-is-equiv-general 2 A
ev-id-equiv A .snd = ev-id-is-hom-general 2 A

ev-id-equiv-β : (A : AbGroup ℓ) (c : coHom 4 A (S₊ 4))
  → fst (fst (ev-id-equiv A)) c ≡ ev₄ (S₊∙ 4) A c ∣ idfun∙ (S₊∙ 4) ∣₂
ev-id-equiv-β A c = refl

ev₄-hom : (X : Pointed ℓ) (A : AbGroup ℓ')
  → coHom 4 A (typ X) → GroupHom (π'Gr 3 X) (AbGroup→Group A)
ev₄-hom = ev-hom₄
