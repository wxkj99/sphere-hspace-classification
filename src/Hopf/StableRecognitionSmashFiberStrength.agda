{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashFiberStrength where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Function using (idfun)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀∙→refl_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionRelativeSmashTopBoundary as Top
import Hopf.StableRecognitionRelativeSmashJointActual as JointValue
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionDoubleFiberJointPointed as PointedJoint

-- One-fiber strength is obtained from the already specified two-fiber
-- source by making the other structure map land in the contractible
-- unit type.  This retains the collapsed-axis and common-point cells.
module Right (A B : Pointed₀) (Y : Type) (g : typ B → Y) where
  module S = Source.At A B Unit* Y (λ _ → tt*) g
  private
    module T = Top.At A B Unit* Y (λ _ → tt*) g

  include : A →∙ S.F.F
  include = (λ a → a , refl) , refl

  projection : Square.On.total-fiber S.Q.square →∙ fiber∙ S.Q.av
  projection = fst , refl

  map : A ⋀∙ S.G.F →∙ fiber∙ S.Q.av
  map = projection ∘∙ (S.map ∘∙ (fst include ⋀∙→refl idfun (typ S.G.F)))

  generator : (a : typ A) (y : typ S.G.F)
    → fst map (inr (a , y)) ≡ (inr (a , fst y) ,
      cong (λ v → inr (a , v)) (snd y) ∙ sym (push (inl a)))
  generator a y = T.top-generator (a , refl) y

module Left (A B : Pointed₀) (X : Type) (f : typ A → X) where
  module S = Source.At A B X Unit* f (λ _ → tt*)
  private
    module J = JointValue.At A B X Unit* f (λ _ → tt*)

  include : B →∙ S.G.F
  include = (λ b → b , refl) , refl

  side : Joint.joint S.Q.square →∙ fiber∙ S.Q.bh
  side = (λ z → fst z , snd (snd z)) , refl

  projection : Square.On.total-fiber S.Q.square →∙ fiber∙ S.Q.bh
  projection = side ∘∙ PointedJoint.map S.Q.square

  map : S.F.F ⋀∙ B →∙ fiber∙ S.Q.bh
  map = projection ∘∙ (S.map ∘∙ (idfun (typ S.F.F) ⋀∙→refl fst include))

  generator : (x : typ S.F.F) (b : typ B)
    → fst map (inr (x , b)) ≡ (inr (fst x , b) ,
      cong (λ v → inr (v , b)) (snd x) ∙ sym (push (inr b)))
  generator x b = cong (fst side) (J.generator x (b , refl))
