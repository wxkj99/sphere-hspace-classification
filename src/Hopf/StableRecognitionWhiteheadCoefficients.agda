{-# OPTIONS --safe --cubical --guardedness #-}
module Hopf.StableRecognitionWhiteheadCoefficients where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Algebra.Group using (Group; GroupStr)
open import Cubical.Algebra.Group.Morphisms
  using (GroupHom; GroupIso; isInKer; isInIm; BijectionIso; IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties
  using (BijectionIso→GroupIso; compGroupIso; invGroupIso)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.Group.Base using (π; πGr)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙)
import Cubical.Homotopy.Group.LES as LES
import Cubical.HITs.Truncation as Tr
import Cubical.HITs.PropositionalTruncation as PT
import Cubical.Cohomology.EilenbergMacLane.Base as E
import Hopf.BoundedKunnethHomotopyGroups as Vanishing
import Hopf.StableRecognitionWhiteheadTower as Tower
import Hopf.StableRecognitionWhiteheadLayers as Layers
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Sphere.EMDetect as EMDetect

-- Exactness and genuinely vanishing endpoint groups make the displayed
-- middle homomorphism invertible.  The forward map is still that map.
exact-groupIso : {L G H R : Group ℓ-zero}
  (left : GroupHom L G) (middle : GroupHom G H) (right : GroupHom H R)
  → ((x : fst G) → isInKer middle x → isInIm left x)
  → ((x : fst H) → isInKer right x → isInIm middle x)
  → isContr (fst L) → isContr (fst R) → GroupIso G H
exact-groupIso {L} {G} {H} {R} left middle right at-G at-H cL cR =
  BijectionIso→GroupIso bijection
  where
  bijection : BijectionIso G H
  BijectionIso.fun bijection = middle
  BijectionIso.inj bijection x kernel = PT.rec (GroupStr.is-set (snd G) _ _)
    (λ (l , p) → sym p
      ∙ cong (fst left) (isContr→isProp cL l (GroupStr.1g (snd L)))
      ∙ IsGroupHom.pres1 (snd left)) (at-G x kernel)
  BijectionIso.surj bijection x = at-H x
    (isContr→isProp cR (fst right x) (GroupStr.1g (snd R)))

-- a = n+2 is the first range where the adjacent fiber is an ordinary
-- pointed EM type with a group coefficient.  No cohomology is used yet.
module At (Y : Pointed₀) (n : ℕ) where
  a : ℕ
  a = suc (suc n)

  module T = Tower.At Y
  module L = Layers.At Y a
  module Transition = LES.πLES (T.transition∙ a)

  Low : Pointed₀
  Low = Tr.∥ typ Y ∥ (suc a) , Tr.∣ pt Y ∣ₕ

  unit : Y →∙ Low
  unit = Tr.∣_∣ₕ , refl

  module Unit = LES.πLES unit

  low-upper-vanishes : isContr (π (suc (suc (suc n))) Low)
  low-upper-vanishes = Vanishing.above (suc n) (suc (suc n)) Low
    (Tr.isOfHLevelTrunc (suc a)) (1 , refl)

  low-lower-vanishes : isContr (π (suc (suc n)) Low)
  low-lower-vanishes = Vanishing.above (suc n) (suc n) Low
    (Tr.isOfHLevelTrunc (suc a)) (0 , refl)

  cover-groupIso : GroupIso (πGr (suc n) (T.space∙ a)) (πGr (suc n) Y)
  cover-groupIso = exact-groupIso
    (Unit.B→fib (suc n)) (Unit.fib→A (suc n)) (Unit.A→B (suc n))
    (Unit.Ker-fib→A⊂Im-B→fib (suc n))
    (Unit.Ker-A→B⊂Im-fib→A (suc n))
    low-upper-vanishes low-lower-vanishes

  upper-upper-vanishes : isContr (π (suc (suc n)) (T.space∙ (suc a)))
  upper-upper-vanishes = Vanishing.below (suc a) (suc n) (T.space∙ (suc a))
    (T.connected (suc a)) (0 , refl)

  upper-lower-vanishes : isContr (π (suc n) (T.space∙ (suc a)))
  upper-lower-vanishes = Vanishing.below (suc a) n (T.space∙ (suc a))
    (T.connected (suc a)) (1 , refl)

  boundary-groupIso : GroupIso (πGr (suc n) (T.space∙ a))
    (πGr n (L.Layer , L.layer-point))
  boundary-groupIso = exact-groupIso
    (Transition.A→B (suc n)) (Transition.B→fib n) (Transition.fib→A n)
    (Transition.Ker-B→fib⊂Im-A→B n)
    (Transition.Ker-fib→A⊂Im-B→fib n)
    upper-upper-vanishes upper-lower-vanishes

  -- This particular isomorphism is boundary after the inverse of the
  -- actual cover projection on homotopy groups.
  coefficient-to-layer : GroupIso (πGr (suc n) Y) (πGr n (L.Layer , L.layer-point))
  coefficient-to-layer = compGroupIso (invGroupIso cover-groupIso) boundary-groupIso

module MappingLayer (A : Type) (n q : ℕ) where
  a : ℕ
  a = suc (suc n)

  M : ℕ
  M = Mapping.height a q

  Y : Pointed₀
  Y = Mapping.Mapping A M

  module C = At Y n
  module L = Layers.At Y a
  module Coeff = Mapping.At A

  actual-coefficient : GroupIso (AbGroup→Group (E.coHomGr q ℤ/2 A))
    (πGr n (L.Layer , L.layer-point))
  actual-coefficient = compGroupIso
    (invGroupIso (Coeff.coefficientGroupIso (suc n) q)) C.coefficient-to-layer

  -- This is a fully instantiated EM recognition, not an assumed input.
  -- Its induced homotopy-group map still needs an explicit comparison
  -- with actual-coefficient before one uses it to normalize page products.
  layer-EM : EM∙ (E.coHomGr q ℤ/2 A) (suc n) ≃∙ (L.Layer , L.layer-point)
  layer-EM = EMDetect.recognise (E.coHomGr q ℤ/2 A) n (L.Layer , L.layer-point)
    L.layer-connected L.layer-truncated actual-coefficient
