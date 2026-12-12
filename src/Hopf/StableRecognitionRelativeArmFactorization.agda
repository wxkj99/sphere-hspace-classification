{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeArmFactorization where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Function using (idfun)
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_; ⋀→∙Homogeneous≡)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionRelativeSmashTopBoundary as Top
import Hopf.StableRecognitionRelativeSmashJointActual as JointValue
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionDoubleFiberJointPointed as PointedJoint
import Hopf.StableRecognitionSmashFiberStrength as Strength

module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Source.At A B X Y f g
  private
    module R = Strength.Right A B Y g
    module L = Strength.Left A B X f
    module T = Top.At A B X Y f g
    module J = JointValue.At A B X Y f g

  top : Square.On.total-fiber S.Q.square →∙ fiber∙ S.Q.av
  top = fst , refl

  side : Joint.joint S.Q.square →∙ fiber∙ S.Q.bh
  side = (λ z → fst z , snd (snd z)) , refl

  left-inclusion : S.F.F ⋀∙ S.G.F →∙ A ⋀∙ S.G.F
  left-inclusion = fst ⋀∙→refl idfun (typ S.G.F)

  right-inclusion : S.F.F ⋀∙ S.G.F →∙ S.F.F ⋀∙ B
  right-inclusion = idfun (typ S.F.F) ⋀∙→refl fst

  module Into (Z : Pointed₀) (homogeneous : isHomogeneous Z) where
    opaque
      left : (h : fiber∙ S.Q.av →∙ Z)
        → h ∘∙ (top ∘∙ S.map) ≡ (h ∘∙ R.map) ∘∙ left-inclusion
      left h = ⋀→∙Homogeneous≡ homogeneous λ x y → cong (fst h)
        (T.top-generator x y ∙ sym (R.generator (fst x) y))

      right : (h : fiber∙ S.Q.bh →∙ Z)
        → h ∘∙ (side ∘∙ (PointedJoint.map S.Q.square ∘∙ S.map))
          ≡ (h ∘∙ L.map) ∘∙ right-inclusion
      right h = ⋀→∙Homogeneous≡ homogeneous λ x y → cong (fst h)
        (cong (fst side) (J.generator x y) ∙ sym (L.generator x (fst y)))
