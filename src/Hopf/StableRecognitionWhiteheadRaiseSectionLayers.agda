{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionWhiteheadRaiseSectionLayers where

-- The original section-level LES raise is the section assembly of the
-- actual pointwise layer raises.  The original chosen face is retained
-- by its proved normalization, rather than silently replaced.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.Group.Morphisms using (GroupIso)
open import Cubical.Algebra.Group.MorphismProperties using (GroupEquiv→GroupIso; compGroupIso)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.Group.Base using (π; πGr; πHom; πIso)
import Hopf.StableRecognitionWhiteheadLooping as Looping
import Hopf.StableRecognitionWhiteheadRaiseLayers as Pointwise
import Hopf.StableRecognitionWhiteheadRaiseSectionFace as Face
import Hopf.StableRecognitionSectionLoopFiberNaturality as Assembly
import Hopf.StableRecognitionPointedLESEquivalence as Coordinates
import Hopf.StableRecognitionPointedLESFiberValue as Value
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionPointedRowBasicNaturality as Row
import Hopf.StableRecognitionLoopLESCoordinates as Loop
import Hopf.StableRecognitionLoopReassociation as Reassociate
import Hopf.StableRecognitionFiberNaturality as Compose
import Hopf.StableRecognitionLocalLoopCoordinates as SectionMaps

module At (B : Type) (F : B → Type) (M a : ℕ) where
  private
    module L = Looping.Sections B F
    module P (b : B) = Looping.MappingTower (F b) M
    module A = Assembly.At B
      (λ b → P.S.space∙ b (suc a)) (λ b → P.S.space∙ b a)
      (λ b → P.T.space∙ b (suc (suc a))) (λ b → P.T.space∙ b (suc a))
      (λ b → P.S.transition∙ b a) (λ b → P.T.transition∙ b (suc a))
      (λ b → ≃∙map (P.raise b (suc a))) (λ b → ≃∙map (P.raise b a))
      (λ b → P.transition-natural b a)

  source : L.stage∙ M (suc a) →∙ L.stage∙ M a
  source = L.transition∙ M a

  target : L.stage∙ (suc M) (suc (suc a)) →∙ L.stage∙ (suc M) (suc a)
  target = L.transition∙ (suc M) (suc a)

  private
    module D = Loop.At target
    square : Coordinates.Coordinates source (Ω→ target) (L.raise M (suc a)) (L.raise M a)
    square = Coordinates.equivalence-square (L.raise M (suc a)) (L.raise M a)
      source (Ω→ target) (L.raise-natural M a)

  layer-raise : fiber∙ source ≃∙ Ω (fiber∙ target)
  layer-raise = compEquiv∙ (Coordinates.Coordinates.fiber-coordinate square) D.fiber-coordinate

  coordinate : (n : ℕ) → GroupIso (πGr n (fiber∙ source)) (πGr (suc n) (fiber∙ target))
  coordinate n = compGroupIso
    (GroupEquiv→GroupIso (πIso (Coordinates.Coordinates.fiber-coordinate square) n))
    (D.layer-coordinate n)

  value : (n : ℕ) (x : π (suc n) (fiber∙ source))
    → Iso.fun (fst (coordinate n)) x
      ≡ Iso.fun (fst (Reassociate.group-coordinate n (fiber∙ target)))
          (fst (πHom n (≃∙map layer-raise)) x)
  value n x = cong (Iso.fun (fst (Reassociate.group-coordinate n (fiber∙ target))))
    (sym (Compose.π-compose n D.fiber-map
      (≃∙map (Coordinates.Coordinates.fiber-coordinate square)) x))

  pointwise-value : (z : typ (fiber∙ source)) (b : B)
    → A.loop-component (fst (≃∙map layer-raise) z) b
      ≡ fst (≃∙map (Pointwise.At.layer-raise (F b) M a)) (A.source-component z b)
  pointwise-value z b =
    cong (λ w → A.loop-component (fst D.fiber-map w) b)
      (Value.value (L.raise M (suc a)) (L.raise M a)
        source (Ω→ target) (L.raise-natural M a) z)
    ∙ cong (λ face → A.loop-component
        (fst D.fiber-map (fst (Square.On.row-map
          (Row.square source (Ω→ target) (≃∙map (L.raise M (suc a)))
            (≃∙map (L.raise M a)) face)) z)) b)
        (Face.At.face-comparison B F M a)
    ∙ A.value z b
    ∙ cong (fst (Loop.At.fiber-map (P.T.transition∙ b (suc a))))
        (sym (Value.value (P.raise b (suc a)) (P.raise b a)
          (P.S.transition∙ b a) (Ω→ (P.T.transition∙ b (suc a)))
          (P.transition-natural b a) (A.source-component z b)))

  source-components : fiber∙ source →∙ Πᵘ∙ B
    (λ b → fiber∙ (P.S.transition∙ b a))
  fst source-components = A.source-component
  snd source-components = refl

  loop-components : Ω (fiber∙ target) →∙ Πᵘ∙ B
    (λ b → Ω (fiber∙ (P.T.transition∙ b (suc a))))
  fst loop-components = A.loop-component
  snd loop-components = refl

  pointwise : loop-components ∘∙ ≃∙map layer-raise
    ≡ SectionMaps.Sections.map B
        (λ b → ≃∙map (Pointwise.At.layer-raise (F b) M a)) ∘∙ source-components
  pointwise = →∙Homogeneous≡ (isHomogeneousPi (λ b → isHomogeneousPath _ _))
    (funExt λ z → funExt (pointwise-value z))
