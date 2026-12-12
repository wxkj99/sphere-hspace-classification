{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelScalarInsertion where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; invGroupIso; GroupIso→GroupHom)
open import Hopf.StableRecognitionBorelLinear
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
import Hopf.StableRecognitionFreeFiniteCoordinates as Coordinates

module On (X : Type) where
  private
    selected : (x : X) → AbGroupHom (CommRing→AbGroup BoolCR) (freeGroup X)
    fst (selected x) b = Coordinates.select b (single x)
    snd (selected x) = makeIsGroupHom (λ b c → Coordinates.select-add b c (single x))

  basis-inclusion : X → AbGroupHom ℤ/2 (freeGroup X)
  basis-inclusion x = compGroupHom (GroupIso→GroupHom (invGroupIso Coordinates.boolean-field)) (selected x)

  on-zero : ∀ x → fst (basis-inclusion x) zero2 ≡ zeroF
  on-zero x = refl

  on-one : ∀ x → fst (basis-inclusion x) one2 ≡ single x
  on-one x = refl
