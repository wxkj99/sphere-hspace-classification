{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralFiberInclusion where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed using (typ; _→∙_; _∘∙_)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Hopf.AdemPresentation using (Sq)
open import Hopf.ActionLaws using (plusH)
open import Hopf.LoopingAction using (τ)
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralRestrictionLinear as Rows
import Hopf.CriticalHeightCoefficientTotal as Total
import Hopf.PrimaryFiber as S

fiber∙ : Maps.Column 1 →∙ Ω (Loop.Space 3)
fiber∙ = Ω→ (Maps.include∙ 3) ∘∙ (Ω→ (Maps.E 2) ∘∙ Maps.E 1)

fiber : typ (Maps.Column 1) → typ (Ω (Loop.Space 3))
fiber = fst fiber∙

value : S.H 6 (typ (Maps.Column 1))
value = plusH 6 (S.act 4 2 (Sq 2) (Rows.Row.three 1))
  (S.act 5 1 (Sq 1) (Rows.Row.four 1))

private
  module A = Total.On (typ (Maps.Column 1))
  module H = Total.On (typ (Loop.Space 3))
  middle = fst (Ω→ (Maps.E 2))
  last = fst (Ω→ (Maps.include∙ 3))

opaque
  restriction : (c : S.H 7 (typ (Loop.Space 3)))
    → Rows.map (Maps.include 3) (H.embed c) ≡ Rows.lower (Maps.Column 3) (Rows.Row.value 3)
    → S.pull 6 fiber (τ (Loop.Space 3) 6 c) ≡ value
  restriction c restricted = A.injective
    (sym (Rows.compose (λ x → last (middle x)) (fst (Maps.E 1)) _)
      ∙ cong (Rows.map (fst (Maps.E 1)))
        (sym (Rows.compose last middle _)
          ∙ cong (Rows.map middle) (Rows.natural (Maps.include∙ 3) (H.embed c))
          ∙ cong (λ v → Rows.map middle (Rows.lower (Ω (Maps.Column 3)) v)) restricted
          ∙ Rows.natural (Maps.E 2) (Rows.lower (Maps.Column 3) (Rows.Row.value 3))
          ∙ cong (Rows.lower (Maps.Column 2)) (Rows.row-stable 2))
      ∙ Rows.row-stable 1
      ∙ sym (A.embed-add 6 _ _))
