{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralStrongDescent where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Sigma using (_×_)
import Cubical.HITs.PropositionalTruncation as PT
import Hopf.CriticalIntegralLoop as Loop
import Hopf.CriticalIntegralLoopCompatible as Maps
import Hopf.CriticalIntegralDescent as Tower

Strong : Tower.Descent → Type
Strong D = Maps.Compatible 3 (Tower.Descent.e₃ D)
  × Maps.Compatible 4 (Tower.Descent.e₄ D)
  × Maps.Compatible 5 (Tower.Descent.e₅ D)
  × Maps.Compatible 6 (Tower.Descent.e₆ D)
  × Maps.Compatible 7 (Tower.Descent.e₇ D)
  × Maps.Compatible 8 (Tower.Descent.e₈ D)
  × Maps.Compatible 9 (Tower.Descent.e₉ D)
  × Maps.Compatible 10 (Tower.Descent.e₁₀ D)
  × Maps.Compatible 11 (Tower.Descent.e₁₁ D)

private
  W : (n : ℕ) → Type
  W n = Σ (Loop.LoopMap n) (Maps.Compatible n)
  Choices : Type
  Choices = W 3 × W 4 × W 5 × W 6 × W 7 × W 8 × W 9 × W 10 × W 11

  opaque
    pair : ∀ {A B : Type} → PT.∥ A ∥₁ → PT.∥ B ∥₁ → PT.∥ A × B ∥₁
    pair = PT.rec2 PT.squash₁ (λ a b → PT.∣ a , b ∣₁)

  choices : PT.∥ Choices ∥₁
  choices = pair (Maps.At.compatible-map 1)
    (pair (Maps.At.compatible-map 2) (pair (Maps.At.compatible-map 3)
    (pair (Maps.At.compatible-map 4) (pair (Maps.At.compatible-map 5)
    (pair (Maps.At.compatible-map 6) (pair (Maps.At.compatible-map 7)
    (pair (Maps.At.compatible-map 8) (Maps.At.compatible-map 9))))))))

  build : Choices → Σ Tower.Descent Strong
  build (a , b , c , d , e , f , g , h , i) =
    record { e₃ = fst a; e₄ = fst b; e₅ = fst c; e₆ = fst d; e₇ = fst e;
      e₈ = fst f; e₉ = fst g; e₁₀ = fst h; e₁₁ = fst i } ,
    snd a , snd b , snd c , snd d , snd e , snd f , snd g , snd h , snd i

opaque
  descents : PT.∥ Σ Tower.Descent Strong ∥₁
  descents = PT.map build choices
