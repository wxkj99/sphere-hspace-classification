{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelCupScalarNaturality where

-- Reduce any specified pair of exponent-two coefficients to the
-- genuine 1-by-1 F2 EM cup.  This is equality of the complete pointed
-- smash maps, before taking their integral homotopy products.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupStr; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using
  (_⨂_; _⊗_; ⊗elimProp; ⊗AnnihilL; ⊗AnnihilR; inducedHom⨂; TensorMultHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡)
open import Cubical.HITs.SmashProduct.Base using (_⋀→∙_)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCoefficientScalars as Scalars
import Hopf.StableRecognitionBorelCoefficientCup as Cup

field-tensor : AbGroupHom (ℤ/2 ⨂ ℤ/2) ℤ/2
field-tensor = TensorMultHom {G' = ℤ/2Ring}

field-double : Two.ExponentTwo ℤ/2
field-double = ℤ/2-elim refl refl

module At (C D E : AbGroup ℓ-zero)
  (c-two : Two.ExponentTwo C) (d-two : Two.ExponentTwo D) (e-two : Two.ExponentTwo E)
  (β : AbGroupHom (C ⨂ D) E) (c : fst C) (d : fst D) where
  private
    module E = AbGroupStr (snd E)
    module Source = Cup.At ℤ/2 ℤ/2 ℤ/2 field-tensor
    module Target = Cup.At C D E β

  left : AbGroupHom ℤ/2 C
  left = Scalars.At.scalar C c-two c

  right : AbGroupHom ℤ/2 D
  right = Scalars.At.scalar D d-two d

  target : AbGroupHom ℤ/2 E
  target = Scalars.At.scalar E e-two (fst β (c ⊗ d))

  private
    lhs = compGroupHom (inducedHom⨂ left right) β
    rhs = compGroupHom field-tensor target

    on-pure : (a b : fst ℤ/2) → fst lhs (a ⊗ b) ≡ fst rhs (a ⊗ b)
    on-pure = ℤ/2-elim
      (ℤ/2-elim
        (cong (fst β) (⊗AnnihilL _) ∙ IsGroupHom.pres1 (snd β))
        (cong (fst β) (⊗AnnihilL d) ∙ IsGroupHom.pres1 (snd β)))
      (ℤ/2-elim
        (cong (fst β) (⊗AnnihilR c) ∙ IsGroupHom.pres1 (snd β))
        refl)

  opaque
    tensor-square : compGroupHom (inducedHom⨂ left right) β
      ≡ compGroupHom field-tensor target
    tensor-square = GroupHom≡ (funExt
      (⊗elimProp (λ _ → E.is-set _ _) on-pure
        (λ x y p q → IsGroupHom.pres· (snd lhs) x y
          ∙ cong₂ E._+_ p q ∙ sym (IsGroupHom.pres· (snd rhs) x y))))

  private
    module N = Cup.Natural ℤ/2 ℤ/2 ℤ/2 C D E field-tensor β left right target tensor-square

  pointed : (n m : ℕ)
    → Cup.em-map target (n +' m) ∘∙ Source.smash n m
      ≡ Target.smash n m ∘∙ (Cup.em-map left n ⋀→∙ Cup.em-map right m)
  pointed = N.pointed

module Coefficients (A : Type) (q r : ℕ)
  (c : Cohomology.coHom q ℤ/2 A) (d : Cohomology.coHom r ℤ/2 A) where
  private
    module C = Cup.Coefficients A q r
    module T = Two.At ℤ/2 field-double
  module Actual = At C.C C.D C.E
    (T.cohomology-double A q) (T.cohomology-double A r) (T.cohomology-double A (q +' r))
    C.tensor-hom c d
  open Actual public using (left; right; target; tensor-square; pointed)
