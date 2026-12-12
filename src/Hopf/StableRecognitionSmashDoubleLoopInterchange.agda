{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionSmashDoubleLoopInterchange where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.HITs.SmashProduct.Base using (_⋀∙_; ⋀→∙Homogeneous≡)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionPointedMappingLoops as Mapping
import Hopf.StableRecognitionPointedMappingLoopSecond as Transpose
import Hopf.StableRecognitionSmashLoopFirst as First
import Hopf.StableRecognitionSmashLoopSecond as Second
import Hopf.StableRecognitionLESBoundaryNaturality as Inverse
import Hopf.StableRecognitionLongRelativeLES as Identity

module At (X Y Z : Pointed₀) (μ : X ⋀∙ Y →∙ Z) where
  module F = First.At X Y Z μ
  module S = Second.At X Y Z μ

  first-second second-first : Ω X ⋀∙ Ω Y →∙ Ω (Ω Z)
  first-second = First.At.loop-first X (Ω Y) (Ω Z) S.loop-second
  second-first = Second.At.loop-second (Ω X) Y (Ω Z) F.loop-first

  private
    move-one : Second.move 1 Z ≡ Inverse.inverse-loop (Ω Z)
    move-one = cong (Transpose.transpose Z ∘∙_) (Identity.loop-identity (Ω Z))
      ∙ ∘∙-idˡ (Transpose.transpose Z)
      ∙ Second.transpose-inverse Z

    moved : Second.move 1 Z ∘∙ first-second ≡ second-first
    moved = ⋀→∙Homogeneous≡ (isHomogeneousPath _ _) λ p q →
      cong (λ h → fst (fst h p) q) (S.adjoint 1)
      ∙ sym (cong (λ h → fst (Ω→ (fst h p)) q) F.curried)

  -- One swap of the two loop coordinates is the actual loop inverse,
  -- before any passage to characteristic-two homotopy groups.
  interchange : second-first ≡ Inverse.inverse-loop (Ω Z) ∘∙ first-second
  interchange = sym moved ∙ cong (_∘∙ first-second) move-one
