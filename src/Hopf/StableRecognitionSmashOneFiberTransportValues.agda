{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashOneFiberTransportValues where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Equiv using (retEq)
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀→∙Homogeneous≡)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionSmashFiberSource as Source
import Hopf.StableRecognitionSmashOneFiberTransport as Transport
import Hopf.StableRecognitionSmashFiberStrength as Strength
import Hopf.StableRecognitionSmashNullSquareSplit as Split
import Hopf.StableRecognitionFiberCollapseNormalization as Path

module At (A B : Pointed₀) (Y : Type) (g : typ B → Y) where
  module T = Transport.At A B Y g
  module S = Strength.Right A B Y g

  constant-generator : (a : typ A) (y : typ T.G.F)
    → fst T.constant (inr (a , y)) ≡ (inr (a , y) , sym (push (inl a)))
  constant-generator a y = cong (fst (Square.On.row-map T.E.top-square))
      (retEq T.U.C.top-projection-equivalence (inr (a , y) , sym (push (inl a))))
    ∙ ΣPathP (refl , sym (lUnit _) ∙ sym (rUnit _))

  arrow-null : T.R.S.av ≡ T.E.T.av
  arrow-null i = Source.StrictSquare.av A T.G.F Unit* Y
    (λ _ → tt*) (λ y → snd y i)

  before-generator : (a : typ A) (y : typ T.G.F)
    → fst T.before (inr (a , y))
      ≡ (inr (a , y) , cong (λ v → inr (a , v)) (snd y) ∙ sym (push (inl a)))
  before-generator a y = cong
      (fst (Split.inverse-map (cong T.family T.null))) (constant-generator a y)
    ∙ Path.fiber-inverse-path-value T.R.S.av arrow-null
      (inr (a , y) , sym (push (inl a)))

  generator : (a : typ A) (y : typ T.G.F)
    → fst T.map (inr (a , y))
      ≡ (inr (a , fst y) ,
        cong (λ v → inr (a , v)) (snd y) ∙ sym (push (inl a)))
  generator a y = cong (fst (Square.On.row-map T.R.top-square)) (before-generator a y)
    ∙ ΣPathP (refl , sym (lUnit _) ∙ sym (rUnit _))

  -- The actual Low target is a homogeneous long layer.  Only after
  -- postcomposing to such a target may generator values be used to
  -- compare the two pointed strengths; the raw source fiber is not
  -- assumed homogeneous.
  module Post (Z : Pointed₀) (homogeneous : isHomogeneous Z)
    (out : T.Target →∙ Z) where
    comparison : out ∘∙ T.map ≡ out ∘∙ S.map
    comparison = ⋀→∙Homogeneous≡ homogeneous λ a y →
      cong (fst out) (generator a y ∙ sym (S.generator a y))
