{-# OPTIONS --safe #-}
module Hopf.MilnorFiniteMatrix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (Bool)
open import Cubical.Data.FinSet.Base using (isFinOrd)
open import Cubical.Relation.Nullary using (Discrete)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.MilnorTriangularLists using (fold)
import Hopf.MilnorFiniteBoolean as Boolean
import Hopf.MilnorFiniteEndomorphism as Endomorphism

module Invert (X : Type) (discrete : Discrete X) (ord : isFinOrd X)
  (entry : X → X → Bool)
  (separates : ∀ (v w : F₂ X)
    → (∀ x → fold (λ y → entry y x) v ≡ fold (λ y → entry y x) w) → v ≡ w) where

  module C = Boolean.Coordinates X discrete
  module B = C.Finite ord

  matrix : F₂ X → X → Bool
  matrix v x = fold (λ y → entry y x) v

  private
    endo : F₂ X → F₂ X
    endo v = B.vector (matrix v)
    injective : ∀ v w → endo v ≡ endo w → v ≡ w
    injective v w same = separates v w λ x → sym (B.coefficient-vector (matrix v) x)
      ∙ cong (λ z → C.coefficient z x) same ∙ B.coefficient-vector (matrix w) x
    module I = Endomorphism.Invert (F₂ X) B.finite endo injective

  opaque
    solve : (X → Bool) → F₂ X
    solve f = Iso.inv I.inversion (B.vector f)

    solves : ∀ f x → matrix (solve f) x ≡ f x
    solves f x = sym (B.coefficient-vector (matrix (solve f)) x)
      ∙ cong (λ v → C.coefficient v x) (Iso.sec I.inversion (B.vector f))
      ∙ B.coefficient-vector f x
