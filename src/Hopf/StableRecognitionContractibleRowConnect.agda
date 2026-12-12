{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionContractibleRowConnect where

-- The actual contractible-row collapse sends the original connecting
-- input to the loop of the specified lower arrow.  This is a formula
-- in the entire loop space, before applying any homotopy group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.HLevels
open import Cubical.Data.Unit using (Unit*; tt*)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
import Hopf.StableRecognitionContractibleRowFubini as Fubini
import Hopf.StableRecognitionPointedRowBasicNaturality as Rows
import Hopf.StableRecognitionLESBoundaryNaturality as Boundary
import Hopf.StableRecognitionFiberBoundary as FromNull

module At {A B C D : Pointed₀}
  (f : A →∙ B) (g : C →∙ D)
  (upper : A →∙ C) (lower : B →∙ D)
  (face : g ∘∙ upper ≡ lower ∘∙ f)
  (contractible : isContr (typ C)) where
  private
    module F = Fubini.At f g upper lower face contractible
    module R = Rows.At F.one-sided-square

  value : (p : typ (Ω B))
    → fst F.original (fst (Boundary.basic f) p) ≡ fst (Ω→ lower) p
  value p = cong (λ h → fst h (fst (Boundary.basic f) p)) F.comparison
    ∙ cong (fst F.unit-collapse) (R.natural-value p)
    ∙ cong (λ h → snd (fst h (fst (Ω→ lower) p)))
        (Boundary.Strict.basic-normalization Unit* (typ D) tt* (λ _ → pt D))

  connect : F.original ∘∙ Boundary.basic f ≡ Ω→ lower
  connect = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt value)

module Null {A B D : Pointed₀} (f : A →∙ B) (lower : B →∙ D)
  (q : lower ∘∙ f ≡ FromNull.constant A D) where
  private
    module F = FromNull.FromNull f lower q
    module R = Rows.At F.square

  value : (p : typ (Ω B))
    → fst F.boundary (fst (Boundary.basic f) p) ≡ fst (Ω→ lower) p
  value p = cong (fst F.collapse) (R.natural-value p)
    ∙ cong (λ h → snd (fst h (fst (Ω→ lower) p)))
        (Boundary.Strict.basic-normalization Unit* (typ D) tt* (λ _ → pt D))

  connect : F.boundary ∘∙ Boundary.basic f ≡ Ω→ lower
  connect = →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt value)
