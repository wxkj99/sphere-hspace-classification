{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelPureCoefficientCup where

-- The precise pure-insertion formula needed by initial comparison:
-- the actual coefficient-induced maps send an ordinary F2 base cup to
-- the cup induced by the specified coefficient tensor homomorphism.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionCohomologyExponentTwo as Two
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelCoefficientMaps as Maps
import Hopf.StableRecognitionBorelCupScalarNaturality as Scalars

module Operation (B : Type) (C D E : AbGroup ℓ-zero) (β : AbGroupHom (C ⨂ D) E) where
  private
    module P = Coefficient.At C D E β

  cup : (p s : ℕ) → Cohomology.coHom p C B → Cohomology.coHom s D B
    → Cohomology.coHom (p +' s) E B
  cup p s = ST.rec2 ST.squash₂ (λ x y → ST.∣ (λ b → P.cup p s (x b) (y b)) ∣₂)

module At (B : Type) (C D E : AbGroup ℓ-zero)
  (c-two : Two.ExponentTwo C) (d-two : Two.ExponentTwo D) (e-two : Two.ExponentTwo E)
  (β : AbGroupHom (C ⨂ D) E) (c : fst C) (d : fst D) where
  private
    module S = Scalars.At C D E c-two d-two e-two β c d
    module O = Operation B C D E β
    module N = Coefficient.Natural ℤ/2 ℤ/2 ℤ/2 C D E Scalars.field-tensor β
      S.left S.right S.target S.tensor-square

  insert-left : (p : ℕ) → Cohomology.coHom p ℤ/2 B → Cohomology.coHom p C B
  insert-left p = Maps.At.map B p S.left

  insert-right : (s : ℕ) → Cohomology.coHom s ℤ/2 B → Cohomology.coHom s D B
  insert-right s = Maps.At.map B s S.right

  insert-target : (t : ℕ) → Cohomology.coHom t ℤ/2 B → Cohomology.coHom t E B
  insert-target t = Maps.At.map B t S.target

  opaque
    formula : (p s : ℕ) (x : Cohomology.coHom p ℤ/2 B) (y : Cohomology.coHom s ℤ/2 B)
      → O.cup p s (insert-left p x) (insert-right s y)
        ≡ insert-target (p +' s) (Cup._⌣_ {G'' = ℤ/2Ring} {n = p} {m = s} x y)
    formula p s = ST.elim2 (λ _ _ → ST.isSetPathImplicit)
      (λ x y → cong ST.∣_∣₂ (funExt λ b → sym (N.value p s (x b) (y b))))

module Fibers (B A : Type) (q r : ℕ)
  (c : Cohomology.coHom q ℤ/2 A) (d : Cohomology.coHom r ℤ/2 A) where
  private
    module C = Coefficient.Coefficients A q r
    module T = Two.At ℤ/2 Scalars.field-double
  module Actual = At B C.C C.D C.E
    (T.cohomology-double A q) (T.cohomology-double A r) (T.cohomology-double A (q +' r))
    C.tensor-hom c d
  open Actual public using (insert-left; insert-right; insert-target; formula)
