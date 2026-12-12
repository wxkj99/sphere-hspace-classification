{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashAdjointSquare where

-- A whole pointed smash square gives the corresponding whole first
-- loop-adjoint square, retaining input and output point paths.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ)
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; _⋀→∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionPointedMappingPreNaturality as Pre
import Hopf.StableRecognitionSmashPairingInputNaturality as Input
import Hopf.StableRecognitionSmashPairingPostNaturality as Output

module At (X Y Z X' Y' Z' : Pointed₀)
  (f : X →∙ X') (g : Y →∙ Y') (h : Z →∙ Z')
  (μ : X ⋀∙ Y →∙ Z) (ν : X' ⋀∙ Y' →∙ Z')
  (homogeneous : isHomogeneous Z')
  (square : h ∘∙ μ ≡ ν ∘∙ (f ⋀→∙ g)) where
  private
    module A = Mapping.Smash X Y Z μ
    module B = Mapping.Smash X' Y' Z' ν
    module Post = Output.At X Y Z Z' μ h homogeneous
    middle = ν ∘∙ (id∙ X' ⋀→∙ g)
    module First = Input.First X X' Y Z' f middle homogeneous
    module Second = Input.Second X' Y Y' Z' g ν homogeneous

    split : ν ∘∙ (f ⋀→∙ g) ≡ middle ∘∙ (f ⋀→∙ id∙ Y)
    split = ⋀→∙Homogeneous≡ homogeneous (λ _ _ → refl)

  adjoint : (k : ℕ)
    → post∘∙ Y (Ω^→ k h) ∘∙ A.adjoint k
      ≡ (Pre.pre g ((Ω^ k) Z') ∘∙ B.adjoint k) ∘∙ Ω^→ k f
  adjoint k = sym (Post.adjoint k)
    ∙ cong (λ pairing → Mapping.Smash.adjoint X Y Z' pairing k) (square ∙ split)
    ∙ First.adjoint k
    ∙ cong (_∘∙ Ω^→ k f) (Second.adjoint k)

  value : (k : ℕ) (p : typ ((Ω^ k) X))
    → Ω^→ k h ∘∙ fst (A.adjoint k) p
      ≡ fst (B.adjoint k) (fst (Ω^→ k f) p) ∘∙ g
  value k p = cong (λ a → fst a p) (adjoint k)
