{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqTop where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat
open import Cubical.Data.Empty using (⊥)
open import Cubical.Data.Fin using (fone)
open import Cubical.HITs.RPn using (RP²; point; line; square)
open import Cubical.HITs.S2 using (S²; S²∙; base; surf)
import Cubical.HITs.S1 as Circle
open import Cubical.HITs.SmashProduct
open import Cubical.HITs.Pushout using (cofib)
open import Cubical.HITs.Sn using (S₊∙)
open import Cubical.HITs.Susp using (Susp; Susp∙; S²IsoSuspS¹)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Cubical.Cohomology.EilenbergMacLane.Groups.RP2
  using (Iso-Ω²K₂-ℤ/2; ℤ/2→H²[RP²,ℤ/2])
open import Sphere.MooreSqProduct
  using (RP²∙; a²∙; a²-generator; a²-nonzero; RP²-smash;
         top-product; external∙)

open import Sphere.MooreSqTopSphere using (sphere-external-nonzero)
open import Sphere.MooreSqTopBoundary public
open import Sphere.MooreSqTopQuotient public
open import Sphere.MooreSqGeometryBase using (RP²-smash-comparison; circle-RP²; RP²-cone)
open import Sphere.MooreSqSuspension using (sphere-double)

open PlusBis

-- The cellular collapse kills the 1-cell and preserves the 2-cell.
-- The one-point HIT S² avoids choices of suspension meridians here.
collapse : RP² → S²
collapse point = base
collapse (line i) = base
collapse (square i j) = surf i j

collapse∙ : RP²∙ →∙ S²∙
collapse∙ = collapse , refl

-- Endpoint normalization needed before a cone can be compared with a
-- sphere loop.  The required 2-cell comparison is not asserted here.
collapse-circle : (s : Circle.S¹) → collapse (circle-RP² s) ≡ base
collapse-circle Circle.base = refl
collapse-circle (Circle.loop i) j = base

collapsed-cone : (s : Circle.S¹) → Path S² base base
collapsed-cone s = cong collapse (RP²-cone s)
  ∙ collapse-circle (fst (sphere-double 0) s)

opaque
  collapsed-cone-base : collapsed-cone Circle.base ≡ refl
  collapsed-cone-base = sym (rUnit refl)

g-raw : S² → EM ℤ/2 2
g-raw base = 0ₖ 2
g-raw (surf i j) = Iso.inv Iso-Ω²K₂-ℤ/2 fone i j

g∙ : S²∙ →∙ EM∙ ℤ/2 2
g∙ = g-raw , refl

g : coHom 2 ℤ/2 S²
g = ST.∣ g-raw ∣₂

opaque
  -- This is the library's explicit cellular generator of H²(RP²; ℤ/2).
  -- Thus step 1 can use its existing computation rather than repeat LES.
  collapse-g-generator : coHomFun {G = ℤ/2} 2 collapse g
    ≡ ℤ/2→H²[RP²,ℤ/2] fone
  collapse-g-generator = cong ST.∣_∣₂ (funExt λ
    { point → refl ; (line i) → refl ; (square i j) → refl })

  a²-is-collapse-g : ST.∣ fst a²∙ ∣₂ ≡ coHomFun {G = ℤ/2} 2 collapse g
  a²-is-collapse-g = a²-generator ∙ sym collapse-g-generator

  g-nonzero : g ≡ 0ₕ 2 → ⊥
  g-nonzero p = a²-nonzero
    (a²-is-collapse-g ∙ cong (coHomFun {G = ℤ/2} 2 collapse) p)

  forget-reflects-class-equality : {A : Pointed₀} (n : ℕ)
    (f h : A →∙ EM∙ ℤ/2 n)
    → ST.∣ fst f ∣₂ ≡ ST.∣ fst h ∣₂ → ST.∣ f ∣₂ ≡ ST.∣ h ∣₂
  forget-reflects-class-equality n f h p = PT.rec (ST.squash₂ _ _)
    (λ q → cong ST.∣_∣₂ (→∙Homogeneous≡ (isHomogeneousEM n) q))
    (Iso.fun ST.PathIdTrunc₀Iso p)

  a²-is-collapse-g-reduced : ST.∣ a²∙ ∣₂ ≡ ST.∣ g∙ ∘∙ collapse∙ ∣₂
  a²-is-collapse-g-reduced = forget-reflects-class-equality 2
    a²∙ (g∙ ∘∙ collapse∙) a²-is-collapse-g

external-class : {A B : Pointed₀} (n m : ℕ)
  → coHomRed n ℤ/2 A → coHomRed m ℤ/2 B
  → coHom (n +' m) ℤ/2 (A ⋀ B)
external-class n m = ST.rec2 ST.squash₂
  (λ f h → ST.∣ fst (external∙ n m f h) ∣₂)

opaque
  external-natural : {A B C D : Pointed₀} (n m : ℕ)
    (f : A →∙ C) (h : B →∙ D)
    (u : C →∙ EM∙ ℤ/2 n) (v : D →∙ EM∙ ℤ/2 m)
    → external∙ n m (u ∘∙ f) (v ∘∙ h)
     ≡ external∙ n m u v ∘∙ (f ⋀→∙ h)
  external-natural n m f h u v =
    ⋀→∙Homogeneous≡ (isHomogeneousEM (n +' m)) (λ _ _ → refl)

sphere-top : coHom 4 ℤ/2 (S²∙ ⋀ S²∙)
sphere-top = ST.∣ fst (external∙ 2 2 g∙ g∙) ∣₂

smash-collapse : RP²∙ ⋀ RP²∙ → S²∙ ⋀ S²∙
smash-collapse = collapse∙ ⋀→ collapse∙

opaque
  sphere-top-nonzero : sphere-top ≡ 0ₕ 4 → ⊥
  sphere-top-nonzero = sphere-external-nonzero g∙ g-nonzero

  top-product-is-collapse-pullback : top-product
    ≡ coHomFun {G = ℤ/2} 4 smash-collapse sphere-top
  top-product-is-collapse-pullback =
    cong₂ (external-class 2 2) a²-is-collapse-g-reduced a²-is-collapse-g-reduced
    ∙ cong (λ f → ST.∣ fst f ∣₂) (external-natural 2 2 collapse∙ collapse∙ g∙ g∙)

  -- Exact endpoint required by twoM₄-nonnull-from-RP²-smash.
  -- No injectivity of smash-collapse is asserted by this reduction.
  top-product-nonzero-from-collapse :
    (sphere-top ≡ 0ₕ 4 → ⊥)
    → ((x : coHom 4 ℤ/2 (S²∙ ⋀ S²∙))
       → coHomFun {G = ℤ/2} 4 smash-collapse x ≡ 0ₕ 4 → x ≡ 0ₕ 4)
    → top-product ≡ 0ₕ 4 → ⊥
  top-product-nonzero-from-collapse nz mono p =
    nz (mono sphere-top (sym top-product-is-collapse-pullback ∙ p))

opaque
  sphere-smash-suspension : (X : Pointed₀)
    → (S²∙ ⋀∙ X) ≃∙ Susp∙ (S₊∙ 1 ⋀ X)
  sphere-smash-suspension X = compEquiv∙
    (⋀≃ (isoToEquiv S²IsoSuspS¹ , refl) (idEquiv∙ X) , refl)
    (isoToEquiv SuspSmashCommIso , refl)

left-collapse : (X : Pointed₀) → RP²∙ ⋀ X → S²∙ ⋀ X
left-collapse X = collapse∙ ⋀→ idfun∙ X

-- This is the exact geometric interface left by the LES proof.
-- An equivalence is unnecessary; the whole-map quotient equation (and
-- hence its top-cell coherence), not merely inl/inr β, is essential.
record CollapseComparison (X : Pointed₀) : Type₀ where
  field
    comparison : cofib (fst (smash-double X)) → RP²∙ ⋀ X
    quotient-β : fst (fst (sphere-smash-suspension X))
      ∘ left-collapse X ∘ comparison ≡ QuotientInjection.quotient X

opaque
  left-collapse-kernel-zero : (X : Pointed₀) → CollapseComparison X
    → (x : coHom 4 ℤ/2 (S²∙ ⋀ X))
    → coHomFun {G = ℤ/2} 4 (left-collapse X) x ≡ 0ₕ 4 → x ≡ 0ₕ 4
  left-collapse-kernel-zero X witness x p = sym (Iso.sec change x)
    ∙ cong (Iso.fun change) suspension-zero
    where
    s : S²∙ ⋀ X → Susp (S₊∙ 1 ⋀ X)
    s = fst (fst (sphere-smash-suspension X))

    change : Iso (coHom 4 ℤ/2 (Susp (S₊∙ 1 ⋀ X))) (coHom 4 ℤ/2 (S²∙ ⋀ X))
    change = equivToIso (fst (coHomEquiv {G = ℤ/2} 4
      (equivToIso (fst (sphere-smash-suspension X)))))

    suspension-zero : Iso.inv change x ≡ 0ₕ 4
    suspension-zero = QuotientInjection.comparison-kernel-zero X
      (CollapseComparison.comparison witness) (s ∘ left-collapse X)
      (CollapseComparison.quotient-β witness) (Iso.inv change x)
      (sym (coHomFun-compose 4 (left-collapse X) s (Iso.inv change x))
       ∙ cong (coHomFun {G = ℤ/2} 4 (left-collapse X)) (Iso.sec change x) ∙ p)

private
  right-collapse : S²∙ ⋀ RP²∙ → S²∙ ⋀ S²∙
  right-collapse = idfun∙ S²∙ ⋀→ collapse∙

opaque
  right-collapse-kernel-zero : CollapseComparison S²∙
    → (x : coHom 4 ℤ/2 (S²∙ ⋀ S²∙))
    → coHomFun {G = ℤ/2} 4 right-collapse x ≡ 0ₕ 4 → x ≡ 0ₕ 4
  right-collapse-kernel-zero witness x p =
    isoFunInjective (equivToIso (fst (coHomEquiv {G = ℤ/2} 4
      (⋀CommIso {A = S²∙} {B = S²∙})))) x (0ₕ 4)
      (left-collapse-kernel-zero S²∙ witness
        (coHomFun {G = ℤ/2} 4 swap-target x) left-zero)
    where
    swap-source : RP²∙ ⋀ S²∙ → S²∙ ⋀ RP²∙
    swap-source = ⋀comm→
    swap-target : S²∙ ⋀ S²∙ → S²∙ ⋀ S²∙
    swap-target = ⋀comm→

    left-zero : coHomFun {G = ℤ/2} 4 (left-collapse S²∙)
      (coHomFun {G = ℤ/2} 4 swap-target x) ≡ 0ₕ 4
    left-zero = coHomFun-compose 4 (left-collapse S²∙) swap-target x
      ∙ coHomFun-smash-cong 4 (swap-target ∘ left-collapse S²∙)
          (right-collapse ∘ swap-source) (λ _ _ → refl) x
      ∙ sym (coHomFun-compose 4 swap-source right-collapse x)
      ∙ cong (coHomFun {G = ℤ/2} 4 swap-source) p

  -- One factor uses X = RP²; only the other uses X = S².  Symmetry is
  -- used to turn the latter's left-collapse into a right-collapse.
  smash-collapse-kernel-zero : CollapseComparison RP²∙ → CollapseComparison S²∙
    → (x : coHom 4 ℤ/2 (S²∙ ⋀ S²∙))
    → coHomFun {G = ℤ/2} 4 smash-collapse x ≡ 0ₕ 4 → x ≡ 0ₕ 4
  smash-collapse-kernel-zero rp sphere x p = right-collapse-kernel-zero sphere x
    (left-collapse-kernel-zero RP²∙ rp
      (coHomFun {G = ℤ/2} 4 right-collapse x)
      (coHomFun-compose 4 (left-collapse RP²∙) right-collapse x
       ∙ coHomFun-smash-cong 4 (right-collapse ∘ left-collapse RP²∙)
           smash-collapse (λ _ _ → refl) x ∙ p))

  top-product-nonzero-from-comparisons : CollapseComparison RP²∙
    → CollapseComparison S²∙ → top-product ≡ 0ₕ 4 → ⊥
  top-product-nonzero-from-comparisons rp sphere =
    top-product-nonzero-from-collapse sphere-top-nonzero
      (smash-collapse-kernel-zero rp sphere)

-- GeometryBase supplies the map and its complete attaching homotopy.
-- What is still needed is its compatibility with the chosen quotient,
-- not an assertion that the comparison map is an equivalence.
CollapseQuotientβ : (X : Pointed₀) → Type₀
CollapseQuotientβ X = fst (fst (sphere-smash-suspension X))
  ∘ left-collapse X ∘ RP²-smash-comparison X ≡ QuotientInjection.quotient X

canonical-collapse-comparison : (X : Pointed₀)
  → CollapseQuotientβ X → CollapseComparison X
CollapseComparison.comparison (canonical-collapse-comparison X β) = RP²-smash-comparison X
CollapseComparison.quotient-β (canonical-collapse-comparison X β) = β

opaque
  top-product-nonzero-from-quotient-β : CollapseQuotientβ RP²∙
    → CollapseQuotientβ S²∙ → top-product ≡ 0ₕ 4 → ⊥
  top-product-nonzero-from-quotient-β rp sphere =
    top-product-nonzero-from-comparisons
      (canonical-collapse-comparison RP²∙ rp)
      (canonical-collapse-comparison S²∙ sphere)
