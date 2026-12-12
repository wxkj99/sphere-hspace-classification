{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.CofibExact where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sigma
open import Cubical.Data.Unit
open import Cubical.HITs.Pushout
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as TR
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.BlakersMassey using (module BlakersMassey□)
open import Cubical.Homotopy.Group.Base
open import Cubical.Homotopy.Group.Properties
open import Cubical.Homotopy.Group.LES using (module π'LES)
open import Cubical.Algebra.Group.Base
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Algebra.Group.MorphismProperties

-- π'Gr n X is the group π_{n+1}(X). Connectivity indices are shifted
-- by two: isConnected 5 X means that X is classically 3-connected.

Exact : ∀ {ℓ₁ ℓ₂ ℓ₃} {G : Group ℓ₁} {H : Group ℓ₂} {K : Group ℓ₃}
  → GroupHom G H → GroupHom H K → Type (ℓ-max ℓ₁ (ℓ-max ℓ₂ ℓ₃))
Exact {H = H} u v = (x : fst H)
  → (isInKer v x → isInIm u x) × (isInIm u x → isInKer v x)

-- Elementary transport of exactness along a group equivalence.
module ExactTransport {ℓ : Level} {G F H K : Group ℓ}
  (e : GroupEquiv G F) (a : GroupHom G H) (v : GroupHom F H)
  (commute : (x : fst G) → fst a x ≡ fst v (fst (fst e) x)) where
  private
    E = fst e
    e⁻ : GroupHom F G
    e⁻ = GroupEquiv→GroupHom (invGroupEquiv e)

  opaque
    at-right : (w : GroupHom H K) → Exact v w → Exact a w
    at-right w ex x .fst ker = PT.rec PT.squash₁
      (λ { (y , p) → PT.∣ (invEq E y ,
        commute (invEq E y) ∙ cong (fst v) (secEq E y) ∙ p) ∣₁ })
      (ex x .fst ker)
    at-right w ex x .snd im = ex x .snd
      (PT.map (λ { (y , p) → fst E y , sym (commute y) ∙ p }) im)

    at-left : (u : GroupHom K F) → Exact u v
      → Exact (compGroupHom u e⁻) a
    at-left u ex x .fst ker = PT.rec PT.squash₁
      (λ { (y , p) → PT.∣ (y , cong (invEq E) p ∙ retEq E x) ∣₁ })
      (ex (fst E x) .fst (sym (commute x) ∙ ker))
    at-left u ex x .snd im = commute x ∙ ex (fst E x) .snd
      (PT.map (λ { (y , p) → y ,
        sym (secEq E (fst u y)) ∙ cong (fst E) p }) im)

    at-middle : {H' K' : Group ℓ}
      → (u : GroupHom H' K') (w : GroupHom K' F) → Exact u w
      → Exact u (compGroupHom w e⁻)
    at-middle u w ex x .fst ker = ex x .fst
      (sym (secEq E (fst w x)) ∙ cong (fst E) ker
        ∙ IsGroupHom.pres1 (snd e))
    at-middle u w ex x .snd im = cong (invEq E) (ex x .snd im)
      ∙ IsGroupHom.pres1 (snd e⁻)

module Cofibre {ℓ : Level} (A B : Pointed ℓ) (f : A →∙ B) where
  C : Pointed ℓ
  C = cofib (fst f) , inl tt

  j : B →∙ C
  fst j = inr
  snd j = transport (λ i → Path (typ C) (inr (snd f i)) (inl tt))
                    (sym (push (pt A)))

  module LES = π'LES {A = B} {B = C} j

  F : Pointed ℓ
  F = LES.fib

  comparison : A →∙ F
  fst comparison a = fst f a , sym (push a)
  snd comparison = ΣPathP (snd f , toPathP refl)

  projection : F →∙ B
  projection = fst , refl

  projection-comparison : projection ∘∙ comparison ≡ f
  projection-comparison = ΣPathP (refl , sym (rUnit (snd f)))

  module Comparison (connA : isConnected 5 (typ A))
                    (connf : isConnectedFun 5 (fst f)) where
    module BM = BlakersMassey□ {A = typ A} {B = Unit} {C = typ B}
      (λ _ → tt) (fst f) 4 4
      (isConnected→isConnectedFun 5 connA) connf

    pullback-fibre : Iso (Σ (Unit × typ B) BM.PushoutPath×) (typ F)
    Iso.fun pullback-fibre ((tt , b) , p) = b , sym p
    Iso.inv pullback-fibre (b , p) = (tt , b) , sym p
    Iso.sec pullback-fibre (b , p) = refl
    Iso.ret pullback-fibre ((tt , b) , p) = refl

    opaque
      comparison-connected : isConnectedFun 8 (fst comparison)
      comparison-connected = isConnectedComp
        (Iso.fun pullback-fibre) BM.toPullback 8
        (isEquiv→isConnected (Iso.fun pullback-fibre)
          (isoToIsEquiv pullback-fibre) 8)
        BM.isConnected-toPullback

    -- n <= 5 is precisely homotopy degree n+1 <= 6.
    comparison-equiv : (n : ℕ) → n ≤ 5
      → GroupEquiv (π'Gr n A) (π'Gr n F)
    comparison-equiv n bound = connectedFun→π'Equiv {A = A} {B = F}
      n comparison (isConnectedFun≤ (3 + n) 8 (fst comparison)
        (suc-≤-suc (suc-≤-suc (suc-≤-suc bound))) comparison-connected)

    opaque
      comparison-commutes : (n : ℕ) (x : π' (suc n) A)
        → fst (π'∘∙Hom n f) x
        ≡ fst (LES.fib→A n) (fst (π'∘∙Hom n comparison) x)
      comparison-commutes n = ST.elim (λ _ → ST.isSetPathImplicit)
        (λ h → cong ST.∣_∣₂
          (cong (_∘∙ h) (sym projection-comparison)
            ∙ ∘∙-assoc projection comparison h))

    -- Exactness at π_{n+1} B, in particular n = 3,4,5.
    cofib-exact : (n : ℕ) → n ≤ 5
      → Exact (π'∘∙Hom n f) (π'∘∙Hom n j)
    cofib-exact n bound = ExactTransport.at-right
      {G = π'Gr n A} {F = π'Gr n F} {H = π'Gr n B} {K = π'Gr n C}
      (comparison-equiv n bound) (π'∘∙Hom n f) (LES.fib→A n)
      (comparison-commutes n) (LES.A→B n)
      (λ x → LES.Ker-A→B⊂Im-fib→A n x , LES.Im-fib→A⊂Ker-A→B n x)

    -- The LES boundary followed by the inverse comparison isomorphism.
    -- n <= 4 gives homotopy degree n+2 <= 6 (n = 3,4 gives k = 5,6).
    boundary : (n : ℕ) → n ≤ 4
      → GroupHom (π'Gr (suc n) C) (π'Gr n A)
    boundary n bound = compGroupHom (LES.B→fib n)
      (GroupEquiv→GroupHom (invGroupEquiv
        (comparison-equiv n (≤-trans bound (1 , refl)))))

    boundary-exact-C : (n : ℕ) (bound : n ≤ 4)
      → Exact (π'∘∙Hom (suc n) j) (boundary n bound)
    boundary-exact-C n bound = ExactTransport.at-middle
      {G = π'Gr n A} {F = π'Gr n F} {H = π'Gr n B} {K = π'Gr n C}
      (comparison-equiv n (≤-trans bound (1 , refl)))
      (π'∘∙Hom n f) (LES.fib→A n) (comparison-commutes n)
      (LES.A→B (suc n)) (LES.B→fib n)
      (λ x → LES.Ker-B→fib⊂Im-A→B n x , LES.Im-A→B⊂Ker-B→fib n x)

    boundary-exact-A : (n : ℕ) (bound : n ≤ 4)
      → Exact (boundary n bound) (π'∘∙Hom n f)
    boundary-exact-A n bound = ExactTransport.at-left
      {G = π'Gr n A} {F = π'Gr n F} {H = π'Gr n B} {K = π'Gr (suc n) C}
      (comparison-equiv n (≤-trans bound (1 , refl)))
      (π'∘∙Hom n f) (LES.fib→A n) (comparison-commutes n) (LES.B→fib n)
      (λ x → LES.Ker-fib→A⊂Im-B→fib n x , LES.Im-B→fib⊂Ker-fib→A n x)

-- Connectivity reconstruction used in C0. These helpers express the
-- truncation induction: a connected pointed type is one degree more
-- connected than its loop space.
opaque
  connected-from-loops : ∀ {ℓ} (n : ℕ) (X : Pointed ℓ)
    → isConnected 2 (typ X)
    → isConnected (suc n) (typ (Ω X))
    → isConnected (suc (suc n)) (typ X)
  connected-from-loops n X connX connΩ = TR.∣ pt X ∣ₕ ,
    TR.elim (λ _ → TR.isOfHLevelTruncPath)
      (λ x → Iso.inv (TR.PathIdTruncIso (suc n)) (paths x .fst))
    where
    paths : (x : typ X) → isConnected (suc n) (pt X ≡ x)
    paths x = TR.rec {n = 1} isPropIsContr
      (λ p → subst (λ y → isConnected (suc n) (pt X ≡ y)) p connΩ)
      (isConnectedPath 1 connX (pt X) x .fst)

opaque
  connected5→π3-trivial : ∀ {ℓ} (X : Pointed ℓ)
    → isConnected 5 (typ X) → isContr (π' 3 X)
  connected5→π3-trivial X connX = isOfHLevelRetractFromIso 0
    (compIso (fst (π'Gr≅πGr 2 X)) TR.setTruncTrunc2Iso)
    (isConnectedPath 2
      (isConnectedPath 3 (isConnectedPath 4 connX (pt X) (pt X)) refl refl)
      refl refl)

opaque
  connected4-π3→connected5 : ∀ {ℓ} (X : Pointed ℓ)
    → isConnected 4 (typ X) → isContr (π' 3 X)
    → isConnected 5 (typ X)
  connected4-π3→connected5 X connX trivial =
    connected-from-loops 3 X (isConnectedSubtr 2 2 connX)
      (connected-from-loops 2 (Ω X) (isConnectedSubtr 2 1 connΩ)
        (connected-from-loops 1 (Ω (Ω X)) connΩ² connΩ³))
    where
    connΩ : isConnected 3 (typ (Ω X))
    connΩ = isConnectedPath 3 connX (pt X) (pt X)

    connΩ² : isConnected 2 (typ (Ω (Ω X)))
    connΩ² = isConnectedPath 2 connΩ refl refl

    connΩ³ : isConnected 2 (typ (Ω (Ω (Ω X))))
    connΩ³ = isOfHLevelRetractFromIso 0
      (invIso (compIso (fst (π'Gr≅πGr 2 X)) TR.setTruncTrunc2Iso)) trivial

  -- The universe-polymorphic terminal map, for connectivity cancellation.
opaque
  constant-connected : ∀ {ℓ} (n : ℕ) (X : Type ℓ)
    → isConnected n X
    → isConnectedFun n {B = Unit* {ℓ}} (λ (_ : X) → tt*)
  constant-connected n X connX tt* = isConnectedRetract n
    fst (λ x → x , refl) (λ _ → refl) connX

  -- In an exact G -> H -> K -> L, surjectivity of G -> H and
  -- triviality of L force K to be trivial.
opaque
  exact-cokernel-trivial : ∀ {ℓ} {G H K L : Group ℓ}
    (u : GroupHom G H) (v : GroupHom H K) (w : GroupHom K L)
    → Exact u v → Exact v w → isSurjective u → isContr (fst L)
    → isContr (fst K)
  exact-cokernel-trivial {K = K} {L = L} u v w exH exK surj contrL =
    GroupStr.1g (snd K) , λ x → sym (trivial x)
    where
    trivial : (x : fst K) → x ≡ GroupStr.1g (snd K)
    trivial x = PT.rec (GroupStr.is-set (snd K) x (GroupStr.1g (snd K)))
      (λ { (y , p) → sym p ∙ exH y .snd (surj y) })
      (exK x .fst
        (isContr→isProp contrL (fst w x) (GroupStr.1g (snd L))))

-- Keep the LES degree symbolic in this opaque helper: reducing the
-- transported LES boundary at a concrete iterated loop degree is expensive.
opaque
  fibre-π-cokernel : ∀ {ℓ} (A B : Pointed ℓ) (f : A →∙ B) (n : ℕ)
    → isSurjective (π'∘∙Hom (suc n) f) → isContr (π' (suc n) A)
    → isContr (π' (suc n) (π'LES.fib {A = A} {B = B} f))
  fibre-π-cokernel A B f n surj trivial = exact-cokernel-trivial
    {G = π'Gr (suc n) A} {H = π'Gr (suc n) B}
    {K = π'Gr n LES.fib} {L = π'Gr n A}
    (LES.A→B (suc n)) (LES.B→fib n) (LES.fib→A n)
    (λ x → LES.Ker-B→fib⊂Im-A→B n x , LES.Im-A→B⊂Ker-B→fib n x)
    (λ x → LES.Ker-fib→A⊂Im-B→fib n x , LES.Im-B→fib⊂Ker-fib→A n x)
    surj trivial
    where
    module LES = π'LES {A = A} {B = B} f

-- C0. The surjectivity hypothesis uses π'Gr 3 = π_4.
module FibreConnectivity {ℓ : Level} (A B : Pointed ℓ) (f : A →∙ B)
  (connA : isConnected 5 (typ A)) (connB : isConnected 5 (typ B))
  (surj : isSurjective (π'∘∙Hom 3 f)) where
  private
    module LES = π'LES {A = A} {B = B} f

  opaque
    fibre-connected4 : isConnectedFun 4 (fst f)
    fibre-connected4 = isConnectedFunCancel'
      {X₀ = typ A} {X₁ = typ B} {X₂ = Unit* {ℓ}}
      (fst f) (λ _ → tt*) 4
      (constant-connected 5 (typ B) connB)
      (constant-connected 4 (typ A) (isConnectedSubtr 4 1 connA))

  opaque
    fibre-π3-trivial : isContr (π' 3 LES.fib)
    fibre-π3-trivial = fibre-π-cokernel A B f 2
      surj (connected5→π3-trivial A connA)

  opaque
    base-fibre-connected5 : isConnected 5 (typ LES.fib)
    base-fibre-connected5 = connected4-π3→connected5 LES.fib
      (fibre-connected4 (pt B)) fibre-π3-trivial

  opaque
    conn-of-π-surj : isConnectedFun 5 (fst f)
    conn-of-π-surj b = TR.rec {n = 1} isPropIsContr
      (λ p → subst (λ y → isConnected 5 (fiber (fst f) y))
        p base-fibre-connected5)
      (isConnectedPath 1 (isConnectedSubtr 2 3 connB) (pt B) b .fst)
