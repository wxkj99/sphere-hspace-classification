{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeSmashJointActual where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Equiv
open import Cubical.HITs.Pushout.Base using (inr)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
open import Cubical.Data.Unit using (Unit*; tt*)
import Hopf.StableRecognitionDoubleFiberJointProjection as Joint
import Hopf.StableRecognitionRelativeSmashJointBoundary as Values
import Hopf.StableRecognitionSmashActualJointSteps as Actual

-- Uniform, untruncated joint formula for the ORIGINAL source map.
-- Unlike the earlier formula, this has no four-face argument and
-- does not use propositional truncation or connectedness anywhere.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  private
    module V = Values.At A B X Y f g
  module S = V.S
  private
    module EF = Actual.FirstVariable S.F.F S.G.F Unit* X Y
      (λ _ → tt*) (λ _ → f (pt A)) (λ _ → g (pt B))
    module ES = Actual.SecondCodomain S.F.F S.G.F Unit* Unit* Y
      (λ _ → tt*) (λ _ → tt*) (λ _ → g (pt B))
    module RF = Actual.FirstVariable S.F.F S.G.F (typ A) X Y
      fst f (λ y → g (fst y))
    module RS = Actual.SecondDomain A S.G.F (typ B) X Y f fst g

    constant-formula : (z : typ (S.F.F ⋀∙ S.G.F))
      → Joint.coordinate S.Null.After.square (fst S.constant-stage z) ≡ V.constant-value z
    constant-formula z =
      EF.extend-natural (fst S.ExtendSecond.map (fst S.U.into-total-fiber z))
      ∙ cong V.first-extension (ES.natural (fst S.U.into-total-fiber z))
      ∙ cong (λ w → V.first-extension (V.second-extension w)) (V.unit-formula z)

    null-formula : (z : typ (S.F.F ⋀∙ S.G.F))
      → Joint.coordinate S.Null.Before.square (fst S.null-stage z) ≡ V.null-value z
    null-formula z = cong
        (λ e → Joint.coordinate S.Null.Before.square (invEq (fst e) (fst S.constant-stage z)))
        S.Null.total-fibers-definition
      ∙ Joint.joint-inverse-path S.Null.Before.square S.Null.squares (fst S.constant-stage z)
      ∙ cong (invEq (fst V.null-equivalence)) (constant-formula z)

  value : typ (S.F.F ⋀∙ S.G.F) → typ (Joint.joint S.Q.square)
  value = V.value

  opaque
    formula : (z : typ (S.F.F ⋀∙ S.G.F))
      → Joint.coordinate S.Q.square (fst S.map z) ≡ value z
    formula z = RS.natural (fst S.RestrictFirst.restrict (fst S.null-stage z))
      ∙ cong V.second-restriction (RF.restrict-natural (fst S.null-stage z))
      ∙ cong (λ w → V.second-restriction (V.first-restriction w)) (null-formula z)

  standard-generator = V.standard-generator

  value-generator : (x : typ S.F.F) (y : typ S.G.F)
    → value (inr (x , y)) ≡ standard-generator x y
  value-generator = V.value-generator

  generator : (x : typ S.F.F) (y : typ S.G.F)
    → Joint.coordinate S.Q.square (fst S.map (inr (x , y))) ≡ standard-generator x y
  generator x y = formula (inr (x , y)) ∙ value-generator x y
