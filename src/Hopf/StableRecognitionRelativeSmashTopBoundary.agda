{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionRelativeSmashTopBoundary where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Fiber using (fiber∙)
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.GroupoidLaws using (lUnit; rUnit; cong-∙)
open import Cubical.Data.Sigma using (ΣPathP)
open import Cubical.HITs.Pushout.Base using (inl; inr; push)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_)
import Hopf.StableRecognitionPointedFiberSquare as Square
import Hopf.StableRecognitionDoubleFiberTopProjection as Top
import Hopf.StableRecognitionRelativeSmashSource as Source
import Hopf.StableRecognitionFiberCollapseNormalization as Transport

-- This is stronger than the upper-left vertex triangle: it computes
-- the ENTIRE first fiber coordinate, including its nullhomotopy path.
-- Only top arrows and their specified path are used on the right;
-- the auxiliary lower pointed-map corrections do not occur there.
module At (A B : Pointed₀) (X Y : Type)
  (f : typ A → X) (g : typ B → Y) where
  module S = Source.At A B X Y f g

  constant-top : typ (S.F.F ⋀∙ S.G.F)
    → typ (fiber∙ S.Null.After.av)
  constant-top z = fst (Square.On.row-map S.ExtendSecond.top-square)
    (invEq S.U.C.top-projection-equivalence z)

  constant-top-formula : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst (fst S.constant-stage z) ≡ constant-top z
  constant-top-formula z = S.ExtendFirst.extend-top
      (fst S.ExtendSecond.map (fst S.U.into-total-fiber z))
    ∙ S.ExtendSecond.map-top (fst S.U.into-total-fiber z)
    ∙ cong (fst (Square.On.row-map S.ExtendSecond.top-square)) (S.U.into-top z)

  top-null-equivalence : fiber∙ S.Null.Before.av ≃∙ fiber∙ S.Null.After.av
  top-null-equivalence = Square.pointed-path-equivalence
    (cong Top.top-fiber S.Null.squares)

  null-top : typ (S.F.F ⋀∙ S.G.F) → typ (fiber∙ S.Null.Before.av)
  null-top z = invEq (fst top-null-equivalence) (constant-top z)

  null-top-formula : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst (fst S.null-stage z) ≡ null-top z
  null-top-formula z = cong (λ e → fst (invEq (fst e) (fst S.constant-stage z)))
      S.Null.total-fibers-definition
    ∙ Top.top-inverse-path S.Null.Before.square S.Null.squares (fst S.constant-stage z)
    ∙ cong (invEq (fst top-null-equivalence)) (constant-top-formula z)

  top-value : typ (S.F.F ⋀∙ S.G.F) → typ (fiber∙ S.Q.av)
  top-value z = fst (Square.On.row-map S.RestrictSecond.top-square)
    (fst (Square.On.row-map S.RestrictFirst.H.square) (null-top z))

  top-triangle : (z : typ (S.F.F ⋀∙ S.G.F))
    → fst (fst S.map z) ≡ top-value z
  top-triangle z = S.RestrictSecond.map-top (fst S.RestrictFirst.restrict (fst S.null-stage z))
    ∙ cong (fst (Square.On.row-map S.RestrictSecond.top-square))
      (S.RestrictFirst.restrict-top (fst S.null-stage z))
    ∙ cong (λ w → fst (Square.On.row-map S.RestrictSecond.top-square)
      (fst (Square.On.row-map S.RestrictFirst.H.square) w)) (null-top-formula z)

  constant-top-generator : (x : typ S.F.F) (y : typ S.G.F)
    → constant-top (inr (x , y)) ≡ (inr (x , y) , sym (push (inl x)))
  constant-top-generator x y = cong (fst (Square.On.row-map S.ExtendSecond.top-square))
      (retEq S.U.C.top-projection-equivalence (inr (x , y) , sym (push (inl x))))
    ∙ ΣPathP (refl , sym (lUnit _) ∙ sym (rUnit _))

  null-top-generator : (x : typ S.F.F) (y : typ S.G.F)
    → null-top (inr (x , y))
      ≡ (inr (x , y) , cong (λ v → inr (x , v)) (snd y) ∙ sym (push (inl x)))
  null-top-generator x y = cong (invEq (fst top-null-equivalence))
      (constant-top-generator x y)
    ∙ Transport.fiber-inverse-path-value S.Null.Before.av
      (cong Square.PointedSquare.top S.Null.squares)
      (inr (x , y) , sym (push (inl x)))

  standard-top-generator : (x : typ S.F.F) (y : typ S.G.F)
    → typ (fiber∙ S.Q.av)
  standard-top-generator x y = inr (fst x , fst y) ,
    cong (λ v → inr (fst x , v)) (snd y) ∙ sym (push (inl (fst x)))

  private
    first-generator : (x : typ S.F.F) (y : typ S.G.F)
      → fst (Square.On.row-map S.RestrictFirst.H.square)
          (inr (x , y) , cong (λ v → inr (x , v)) (snd y) ∙ sym (push (inl x)))
        ≡ (inr (fst x , y) ,
          cong (λ v → inr (fst x , v)) (snd y) ∙ sym (push (inl (fst x))))
    first-generator x y = ΣPathP (refl , sym (lUnit _) ∙ sym (rUnit _)
      ∙ cong-∙ (fst S.RestrictFirst.H.α)
        (cong (λ v → inr (x , v)) (snd y)) (sym (push (inl x))))

    second-generator : (x : typ S.F.F) (y : typ S.G.F)
      → fst (Square.On.row-map S.RestrictSecond.top-square)
          (inr (fst x , y) ,
            cong (λ v → inr (fst x , v)) (snd y) ∙ sym (push (inl (fst x))))
        ≡ standard-top-generator x y
    second-generator x y = ΣPathP (refl , sym (lUnit _) ∙ sym (rUnit _))

  top-generator : (x : typ S.F.F) (y : typ S.G.F)
    → fst (fst S.map (inr (x , y))) ≡ standard-top-generator x y
  top-generator x y = top-triangle (inr (x , y))
    ∙ cong (λ w → fst (Square.On.row-map S.RestrictSecond.top-square)
        (fst (Square.On.row-map S.RestrictFirst.H.square) w)) (null-top-generator x y)
    ∙ cong (fst (Square.On.row-map S.RestrictSecond.top-square)) (first-generator x y)
    ∙ second-generator x y
