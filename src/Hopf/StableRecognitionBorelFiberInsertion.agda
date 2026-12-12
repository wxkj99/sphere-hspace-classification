{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionBorelFiberInsertion where

-- The coefficient insertion associated to an ORIGINAL fibre monomial
-- sends 1 to its actual classOf.  Its coordinates are exactly the
-- specified finite enumeration's Kronecker delta, as group homomorphisms.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.Fin using () renaming (fzero to zero2; fone to one2)
import Cubical.Data.SumFin as SF
import Cubical.Data.FinData as FD
open import Cubical.Algebra.AbGroup using (AbGroupHom)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.Group.Instances.IntMod using (ℤ/2-elim)
open import Cubical.Algebra.Group.Morphisms using (IsGroupHom)
open import Cubical.Algebra.Group.MorphismProperties using
  (makeIsGroupHom; compGroupHom; idGroupHom; trivGroupHom; GroupHom≡; GroupEquiv→GroupHom)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import Hopf.StableRecognitionIndices using (Mon)
open import Hopf.StableRecognition using (K; χ; classOf)
open import Hopf.StableRecognitionBorelLinear using (single)
import Hopf.StableRecognitionBorelScalarInsertion as Scalar
import Hopf.StableRecognitionFreeFiniteCoordinates as Free
import Hopf.StableRecognitionFiniteFiberCoordinates as Fiber

selector : Bool → AbGroupHom ℤ/2 ℤ/2
selector false = trivGroupHom
selector true = idGroupHom

selector-zero : ∀ b → fst (selector b) zero2 ≡ zero2
selector-zero false = refl
selector-zero true = refl

selector-one : ∀ b → fst (selector b) one2 ≡ Iso.fun (fst Free.boolean-field) b
selector-one false = refl
selector-one true = refl

module At (m : ℕ) (positive : 0 < m) (Q q : ℕ) (bound : q ≤ Q)
  (recognized : isEquiv (χ m q)) where
  module C = Fiber.At m positive Q q bound recognized
  module S = Scalar.On (Mon m q)

  injection : Mon m q → AbGroupHom ℤ/2 (E.coHomGr q ℤ/2 (K m))
  injection b = compGroupHom (S.basis-inclusion b) C.Eval.hom

  injection-one : (b : Mon m q) → fst (injection b) one2 ≡ classOf b
  injection-one b = cong (χ m q) (S.on-one b) ∙ C.Eval.on-single b

  projection : FD.Fin C.number → AbGroupHom (E.coHomGr q ℤ/2 (K m)) ℤ/2
  projection i = compGroupHom (GroupEquiv→GroupHom C.coefficient-equivalence)
    ((λ f → f i) , makeIsGroupHom (λ _ _ → refl))

  delta : (b : Mon m q) → FD.Fin C.number → Bool
  delta b i = Free.delta (fst (snd (C.F.finite-monomials q bound)) b) (SF.FinData→SumFin i)

  coordinate-on-monomial : (b : Mon m q) (i : FD.Fin C.number)
    → fst (projection i) (classOf b) ≡ Iso.fun (fst Free.boolean-field) (delta b i)
  coordinate-on-monomial b i = cong (fst (projection i)) (sym (C.Eval.on-single b))
    ∙ cong (λ v → v i) (C.coefficient-on-evaluation (single b))
    ∙ cong (Iso.fun (fst Free.boolean-field))
      (funExt⁻ (Free.coordinates-single C.number (fst (snd (C.F.finite-monomials q bound)) b)) (SF.FinData→SumFin i))

  projection-injection : (b : Mon m q) (i : FD.Fin C.number)
    → compGroupHom (injection b) (projection i) ≡ selector (delta b i)
  projection-injection b i = GroupHom≡ (funExt (ℤ/2-elim at-zero at-one))
    where
    at-zero : fst (projection i) (fst (injection b) zero2) ≡ fst (selector (delta b i)) zero2
    at-zero = IsGroupHom.pres1 (snd (compGroupHom (injection b) (projection i)))
      ∙ sym (selector-zero (delta b i))
    at-one : fst (projection i) (fst (injection b) one2) ≡ fst (selector (delta b i)) one2
    at-one = cong (fst (projection i)) (injection-one b) ∙ coordinate-on-monomial b i
      ∙ sym (selector-one (delta b i))

  ordinary-projection : (A : Type) (p : ℕ) (i : FD.Fin C.number)
    → C.Over.projection A p i ≡ projection i
  ordinary-projection A p i = GroupHom≡ refl
