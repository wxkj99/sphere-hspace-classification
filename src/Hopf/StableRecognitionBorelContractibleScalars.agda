{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelContractibleScalars where

-- A contractible actual basis has exactly one F2 coordinate.  Both
-- inverse maps are explicit: insertion of the chosen basis element,
-- and parity of the finite list of summands.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Bool using (true)
open import Cubical.Data.Fin using () renaming (fone to one2)
open import Cubical.Algebra.AbGroup using (AbGroupHom; AbGroupIso)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; idGroupHom; GroupIso→GroupHom)
open import Cubical.Algebra.CommRing.Base using (CommRing→AbGroup)
open import Cubical.Algebra.CommRing.Instances.Bool using (BoolCR)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionBorelLinear using (single)
open import Hopf.StableRecognitionBorelHomology using (freeGroup)
import Hopf.StableRecognitionBorelScalarInsertion as Scalar
import Hopf.StableRecognitionFreeFiniteCoordinates as Free
import Hopf.StableRecognitionBorelFreeGroupExt as Ext

module On (X : Type) (contractible : isContr X) where
  module S = Scalar.On X

  private
    parity-hom : AbGroupHom (freeGroup X) (CommRing→AbGroup BoolCR)
    fst parity-hom = Free.Parity.parity (λ _ → true)
    snd parity-hom = makeIsGroupHom (Free.Parity.add (λ _ → true))

  count-hom : AbGroupHom (freeGroup X) ℤ/2
  count-hom = compGroupHom parity-hom (GroupIso→GroupHom Free.boolean-field)

  inclusion : AbGroupHom ℤ/2 (freeGroup X)
  inclusion = S.basis-inclusion (fst contractible)

  count-single : (x : X) → fst count-hom (single x) ≡ one2
  count-single x = cong (Iso.fun (fst Free.boolean-field))
    (Free.Parity.on-single (λ _ → true) x)

  count-inclusion : (c : fst ℤ/2) → fst count-hom (fst inclusion c) ≡ c
  count-inclusion = ℤ/2-elim refl refl

  inclusion-count : (v : F₂ X) → fst inclusion (fst count-hom v) ≡ v
  inclusion-count = Ext.on-singles {X = X} {G = freeGroup X} (compGroupHom count-hom inclusion) idGroupHom
    (λ x → cong (fst inclusion) (count-single x)
      ∙ S.on-one (fst contractible) ∙ cong single (snd contractible x))

  scalar-iso : Iso (fst ℤ/2) (F₂ X)
  Iso.fun scalar-iso = fst inclusion
  Iso.inv scalar-iso = fst count-hom
  Iso.sec scalar-iso = inclusion-count
  Iso.ret scalar-iso = count-inclusion

  scalar-group-iso : AbGroupIso ℤ/2 (freeGroup X)
  fst scalar-group-iso = scalar-iso
  snd scalar-group-iso = snd inclusion
