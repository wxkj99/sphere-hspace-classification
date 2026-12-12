{-# OPTIONS --safe --cubical #-}
module Sphere.MooreFinalRPNaturality where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path
open import Cubical.Data.Sigma
open import Cubical.HITs.S1 using (S¹; base; loop)
open import Cubical.HITs.RPn using (RP²; point; line; square)
open import Sphere.MooreSqSuspension using (sphere-double)
open import Sphere.MooreSqGeometryBase
  using (circle-RP²; circle-double-action; RP²-double-null)

open import Sphere.MooreFinalPath using (cong-comp-square; cong-cancel-square)

opaque
  unfolding circle-double-action
  double-action-square : {Y Z : Type₀} (f : Y → Z) (g : S¹ → Y)
    → PathP (λ k → cong (f ∘ g ∘ fst (sphere-double 0)) loop
                     ≡ cong-∙ f (cong g loop) (cong g loop) k)
        (cong (cong f) (circle-double-action g))
        (circle-double-action (f ∘ g))
  double-action-square f g =
    cong-∙ (cong f) first second ◁ assembled
    where
    first : cong (g ∘ fst (sphere-double 0)) loop
      ≡ cong g (loop ∙ refl) ∙ cong g (loop ∙ refl)
    first = cong-∙ g (loop ∙ refl) (loop ∙ refl)
    second : cong g (loop ∙ refl) ∙ cong g (loop ∙ refl)
      ≡ cong g loop ∙ cong g loop
    second = cong₂ _∙_ (cong (cong g) (sym (rUnit loop)))
                        (cong (cong g) (sym (rUnit loop)))
    assembled : PathP (λ k → cong (f ∘ g ∘ fst (sphere-double 0)) loop
                            ≡ cong-∙ f (cong g loop) (cong g loop) k)
      (cong (cong f) first ∙ cong (cong f) second)
      (circle-double-action (f ∘ g))
    assembled k = cong-comp-square f g (loop ∙ refl) (loop ∙ refl) k
      ∙ (λ j → cong-∙ f (cong g (rUnit loop (~ j)))
                         (cong g (rUnit loop (~ j))) k)

opaque
  unfolding RP²-double-null
  RP-null-natural : {Z : Type₀} (f : RP² → Z)
    → cong (cong f) RP²-double-null
      ≡ circle-double-action (f ∘ circle-RP²)
        ∙ cong (sym (cong f line) ∙_) (sym (cong (cong f) square))
        ∙ rCancel (sym (cong f line))
  RP-null-natural f = cong-∙ (cong f) first (second ∙ third)
    ∙ cong (cong (cong f) first ∙_) (cong-∙ (cong f) second third)
    ∙ (λ k → double-action-square f circle-RP² k
      ∙ (λ j → cong-∙ f (sym line) (square (~ j)) k)
      ∙ cong-cancel-square f (sym line) k)
    where
    first : cong (circle-RP² ∘ fst (sphere-double 0)) loop
      ≡ sym line ∙ sym line
    first = circle-double-action circle-RP²
    second : sym line ∙ sym line ≡ sym line ∙ line
    second = cong (sym line ∙_) (sym square)
    third : sym line ∙ line ≡ refl
    third = rCancel (sym line)
