{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalPrimitiveFourTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv using (_≃_; invEq; retEq; secEq)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.EilenbergMacLane.Base using (0ₖ)
open import LW.CohBase using (H; cupH; pullH)
open import LW.AdemAlgebra using (pull-cup)
open import Hopf.ActionLaws using (zeroH; plusH; pull-plus)
open import Hopf.LiftIndependence using (pull-comp)
import Hopf.CriticalEvaluationCore as Core
import Hopf.CriticalPrimitiveDegreeFour as Four
import Hopf.CriticalPrimitiveNormal as Normal
import Hopf.DetectorPowers as Powers

module At (Z : Type) (equivalence : Z ≃ Four.G) where
  forward : Z → Four.G
  forward = fst equivalence
  backward : Four.G → Z
  backward = invEq equivalence
  p-map : Z → Core.P
  p-map z = fst (forward z)
  a-map : Z → Core.K 4
  a-map z = fst (snd (forward z))
  x : H 2 Z
  x = pullH 2 p-map Core.y
  x² : H 4 Z
  x² = cupH 2 2 x x
  a : H 4 Z
  a = ST.∣ a-map ∣₂
  scale : Bool → H 4 Z → H 4 Z
  scale = Four.scale
  section : Core.P → Z
  section z = backward (z , 0ₖ 4 , 0ₖ 5)

  private
    opaque
      bottom-section : (z : Core.P) → p-map (section z) ≡ z
      bottom-section z = cong fst (secEq equivalence (z , 0ₖ 4 , 0ₖ 5))
    opaque
      section-pull : (z : H 4 Core.P) → pullH 4 section (pullH 4 p-map z) ≡ z
      section-pull = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (funExt λ z → cong f (bottom-section z))
    opaque
      inverse-pull : (z : H 4 Z) → pullH 4 forward (pullH 4 backward z) ≡ z
      inverse-pull = ST.elim (λ _ → ST.isSetPathImplicit) λ f →
        cong ST.∣_∣₂ (funExt λ g → cong f (retEq equivalence g))

  opaque
    square-coordinate : pullH 4 p-map (Core.yPow 2) ≡ x²
    square-coordinate = cong (pullH 4 p-map) Normal.power-two ∙ pull-cup 2 2 p-map Core.y Core.y

  private
    pull-scale : ∀ {W : Type} (f : Z → W) (bit : Bool) (z : H 4 W)
      → pullH 4 f (Four.scale bit z) ≡ scale bit (pullH 4 f z)
    pull-scale f false z = refl
    pull-scale f true z = refl

  opaque
    pull-normal : (λ₂ η : Bool) → pullH 4 forward (Four.normal λ₂ η)
      ≡ plusH 4 (scale λ₂ x²) (scale η a)
    pull-normal λ₂ η = sym (pull-plus 4 forward
        (pullH 4 Four.p (Four.scale λ₂ (Core.yPow 2)))
        (pullH 4 Four.a (Four.scale η (Core.ι 4))))
      ∙ cong₂ (plusH 4)
        (pull-comp 4 forward Four.p (Four.scale λ₂ (Core.yPow 2))
          ∙ pull-scale p-map λ₂ (Core.yPow 2) ∙ cong (scale λ₂) square-coordinate)
        (pull-comp 4 forward Four.a (Four.scale η (Core.ι 4))
          ∙ pull-scale a-map η (Core.ι 4))

  opaque
    coordinates : (z : H 4 Z) → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
      (z ≡ plusH 4 (scale λ₂ x²) (scale η a))
    coordinates z = choose (Four.coordinates (pullH 4 backward z))
      where
      choose : (Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
          (pullH 4 backward z ≡ Four.normal λ₂ η))
        → Σ[ λ₂ ∈ Bool ] Σ[ η ∈ Bool ]
          (z ≡ plusH 4 (scale λ₂ x²) (scale η a))
      choose (λ₂ , η , eq) = λ₂ , η , sym (inverse-pull z)
        ∙ cong (pullH 4 forward) eq ∙ pull-normal λ₂ η

    square-nonzero : ¬ (x² ≡ zeroH 4)
    square-nonzero killed = Powers.powers-nonzero 2
      (sym (section-pull (Core.yPow 2)) ∙ cong (pullH 4 section) (square-coordinate ∙ killed))
