{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqGeometry where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Data.Sigma
open import Cubical.Data.Empty using (⊥)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.PropositionalTruncation as PT
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Morphisms
open import Cubical.Cohomology.EilenbergMacLane.Base
open import Sphere.Steenrod.Base using (Sq; Sq-nat)
open import Sphere.Moore using (M₄∙)
open import Sphere.MooreTwo using (twoM₄)
open import Sphere.MooreSqCofibre using (twoM₄-nonnull-from-Sq²)
open import Sphere.MooreSqStable
  using (σ²; Sq²-σ²-nonzero; forget-Sq²-nonzero; cup-square-detects-Sq²)
open import Sphere.MooreSqProduct using (z; top-product; z-square-is-top-product)
open import Cubical.HITs.Susp
open import Cubical.HITs.Pushout using (cofib∙)
open import Cubical.HITs.SmashProduct
open import Sphere.MooreSqGeometryBase public
open import Sphere.MooreSqGeometryDouble public
open import Sphere.MooreTwo using (M′∙)
open import Sphere.MooreSqCofibre using (K; K∙)
open import Sphere.MooreSqSuspension
open import Sphere.MooreSqProduct using (RP²∙; RP²-smash)

-- Step (d), abstract in both smash factors.  The library interchange
-- is pointed at the left-hand suspension's north pole.
opaque
  smash-equivalence∙ : {A B C D : Pointed₀}
    → A ≃∙ B → C ≃∙ D → (A ⋀∙ C) ≃∙ (B ⋀∙ D)
  smash-equivalence∙ e f = ⋀≃ e f , refl

  smash-comm∙ : (A B : Pointed₀) → (A ⋀∙ B) ≃∙ (B ⋀∙ A)
  smash-comm∙ A B = isoToEquiv ⋀CommIso , refl

  smash-suspension-left∙ : (A B : Pointed₀)
    → (Susp∙ (typ A) ⋀∙ B) ≃∙ Susp∙ (A ⋀ B)
  smash-suspension-left∙ A B = isoToEquiv SuspSmashCommIso , refl

  smash-suspension-right∙ : (A B : Pointed₀)
    → (A ⋀∙ Susp∙ (typ B)) ≃∙ Susp∙ (A ⋀ B)
  smash-suspension-right∙ A B = compEquiv∙
    (smash-comm∙ A (Susp∙ (typ B)))
    (compEquiv∙ (smash-suspension-left∙ B A)
      (congSuspEquiv (fst (smash-comm∙ B A)) , refl))

  smash-double-suspension-right∙ : (A B : Pointed₀)
    → (A ⋀∙ Susp∙ (Susp (typ B))) ≃∙ Susp∙ (Susp (A ⋀ B))
  smash-double-suspension-right∙ A B = compEquiv∙
    (smash-suspension-right∙ A (Susp∙ (typ B)))
    (congSuspEquiv (fst (smash-suspension-right∙ A B)) , refl)

  P-smash-M′ : (P∙ ⋀∙ M′∙) ≃∙ Susp∙ (Susp (P∙ ⋀ P∙))
  P-smash-M′ = compEquiv∙
    (smash-equivalence∙ (idEquiv∙ P∙) M′-double-suspension)
    (smash-double-suspension-right∙ P∙ P∙)

  -- This assembly records the exact remaining geometric inputs.
  geometry-from-cofibre-smash : K∙ ≃∙ (P∙ ⋀∙ M′∙)
    → P∙ ≃∙ RP²∙ → K∙ ≃∙ Susp∙ (Susp (typ RP²-smash))
  geometry-from-cofibre-smash e p = compEquiv∙ e
    (compEquiv∙ P-smash-M′
      (congSuspEquiv (congSuspEquiv (⋀≃ p p)) , refl))

  geometry-input-from-cofibre-smash : K∙ ≃∙ (P∙ ⋀∙ M′∙)
    → P∙ ≃∙ RP²∙ → K ≃ Susp (Susp (typ RP²-smash))
  geometry-input-from-cofibre-smash e p =
    fst (geometry-from-cofibre-smash e p)

opaque
  -- A degree-six monomorphism suffices; no equivalence is used here.
  Sq²-map-nonzero : {A B : Type₀} (f : A → B)
    → ((u v : coHom 6 ℤ/2 B)
       → coHomFun 6 f u ≡ coHomFun 6 f v → u ≡ v)
    → (x : coHom 4 ℤ/2 B)
    → (Sq {n = 4} 2 x ≡ 0ₕ 6 → ⊥)
    → Sq {n = 4} 2 (coHomFun 4 f x) ≡ 0ₕ 6 → ⊥
  Sq²-map-nonzero f injective x nonzero h = nonzero
    (injective (Sq {n = 4} 2 x) (0ₕ 6)
      (Sq-nat f {n = 4} 2 x ∙ h
       ∙ sym (IsGroupHom.pres1 (snd (coHomHom {G = ℤ/2} 6 f)))))

  twoM₄-nonnull-from-map : (φ : K → Susp (Susp (typ RP²-smash)))
    → ((u v : coHom 6 ℤ/2 (Susp (Susp (typ RP²-smash))))
       → coHomFun 6 φ u ≡ coHomFun 6 φ v → u ≡ v)
    → (top-product ≡ 0ₕ 4 → ⊥)
    → PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁ → ⊥
  twoM₄-nonnull-from-map φ injective top-nonzero =
    twoM₄-nonnull-from-Sq²
      (coHomFun 4 φ (ST.map fst (σ² RP²-smash z)))
      (Sq²-map-nonzero φ injective (ST.map fst (σ² RP²-smash z))
        (forget-Sq²-nonzero (Susp∙ (Susp (typ RP²-smash)))
          (σ² RP²-smash z)
          (Sq²-σ²-nonzero RP²-smash z
            (cup-square-detects-Sq² RP²-smash z
              (λ p → top-nonzero (sym z-square-is-top-product ∙ p))))))

opaque
  -- Step (b) instantiated once at the desuspension of the Moore space.
  K-smash-double : K∙ ≃∙ cofib∙ (sphere-double 0 ⋀→ idfun∙ M′∙)
  K-smash-double = compEquiv∙ K-suspension-double
    (SuspensionSmashDouble.double-cofibre-smash M′∙)

-- Named, explicit remaining inputs for the map-based route.  This record
-- has no inhabitant asserted here: quotient compatibility and the induced
-- degree-six injectivity are still geometric obligations.
record GeometryMapInput : Type₀ where
  field
    geometry-map : K → Susp (Susp (typ RP²-smash))
    geometry-map-H⁶-injective :
      (u v : coHom 6 ℤ/2 (Susp (Susp (typ RP²-smash))))
      → coHomFun 6 geometry-map u ≡ coHomFun 6 geometry-map v → u ≡ v

opaque
  twoM₄-nonnull-from-geometry-map : GeometryMapInput
    → (top-product ≡ 0ₕ 4 → ⊥)
    → PT.∥ twoM₄ ≡ const∙ M₄∙ M₄∙ ∥₁ → ⊥
  twoM₄-nonnull-from-geometry-map input = twoM₄-nonnull-from-map
    (GeometryMapInput.geometry-map input)
    (GeometryMapInput.geometry-map-H⁶-injective input)
