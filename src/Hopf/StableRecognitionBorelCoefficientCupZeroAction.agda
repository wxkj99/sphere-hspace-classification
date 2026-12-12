{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelCoefficientCupZeroAction where

-- Degree-zero coefficient action on EVERY right EM element.  This
-- generalizes the library's tensor neutral calculation to arbitrary
-- abelian groups and an arbitrary chosen left coefficient, without
-- assuming a ring structure or a finite basis on the right group.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Path
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup; AbGroupHom)
open import Cubical.Algebra.AbGroup.TensorProduct using (_⨂_; _⊗_; rIncl⨂)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupHom≡; idGroupHom)
open import Cubical.Homotopy.EilenbergMacLane.Base
  renaming (elim to EM-elim; elim2 to EM-elim2)
open import Cubical.Homotopy.EilenbergMacLane.Properties
open import Cubical.HITs.EilenbergMacLane1 using (embase-raw; emloop-raw)
open import Cubical.HITs.Susp using (north; south; merid)
import Cubical.HITs.Truncation as Trunc
open Trunc using (∣_∣ₕ)
import Cubical.HITs.SetTruncation as ST
import Cubical.Homotopy.EilenbergMacLane.CupProductTensor as Tensor
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Hopf.StableRecognitionBorelCoefficientCup as Coefficient
import Hopf.StableRecognitionBorelPureCoefficientCup as Ordinary

module TensorAction (C D : AbGroup ℓ-zero) (c : fst C) where
  action : (n : ℕ) (x : EM D n)
    → Tensor._⌣ₖ_ {G' = C} {H' = D} {n = 0} {m = n} c x
      ≡ inducedFun-EM (rIncl⨂ c) n x
  action zero x = refl
  action (suc zero) = EM-raw'-elim D 1 (λ _ → hLevelEM _ 1 _ _)
    λ { embase-raw → refl ; (emloop-raw g i) → refl }
  action (suc (suc n)) =
    Trunc.elim (λ _ → isOfHLevelPath (4 + n) (hLevelEM _ (2 + n)) _ _)
      (help n (action (suc n)))
    where
    help : (n : ℕ)
      → ((x : EM D (suc n))
        → Tensor._⌣ₖ_ {G' = C} {H' = D} {n = 0} {m = suc n} c x
          ≡ inducedFun-EM (rIncl⨂ c) (suc n) x)
      → (x : EM-raw D (suc (suc n)))
      → Tensor._⌣ₖ_ {G' = C} {H' = D} {n = 0} {m = 2 + n} c ∣ x ∣ₕ
        ≡ inducedFun-EM (rIncl⨂ c) (suc (suc n)) ∣ x ∣ₕ
    help n ind north = refl
    help n ind south i = ∣ merid ptEM-raw i ∣ₕ
    help n ind (merid x i) j = square j i
      where
      square : PathP (λ i → 0ₖ {G = C ⨂ D} (suc (suc n)) ≡ ∣ merid ptEM-raw i ∣ₕ)
        (EM→ΩEM+1 (suc n)
          (Tensor._⌣ₖ_ {G' = C} {H' = D} {n = 0} {m = suc n} c (EM-raw→EM D _ x)))
        (cong (inducedFun-EM (rIncl⨂ c) (suc (suc n))) (cong ∣_∣ₕ (merid x)))
      square = (cong (EM→ΩEM+1 (suc n))
          (ind (EM-raw→EM D (suc n) x) ∙ sym (EM-raw→EM-funct _ (rIncl⨂ c) x))
        ∙ EM→ΩEM+1∘EM-raw→EM n (inducedFun-EM-raw (rIncl⨂ c) (suc n) x))
        ◁ (λ i j → ∣ compPath-filler (merid (inducedFun-EM-raw (rIncl⨂ c) (suc n) x))
          (sym (merid ptEM-raw)) (~ i) j ∣ₕ)

module At (C D : AbGroup ℓ-zero) (β : AbGroupHom (C ⨂ D) D)
  (unit : fst C) (unit-law : (y : fst D) → fst β (unit ⊗ y) ≡ y) where
  private
    module Cup = Coefficient.At C D D β
    action-hom : compGroupHom (rIncl⨂ unit) β ≡ idGroupHom
    action-hom = GroupHom≡ (funExt unit-law)

  value : (n : ℕ) (y : EM D n) → Cup.cup 0 n unit y ≡ y
  value n y = cong (inducedFun-EM β n) (TensorAction.action C D unit n y)
    ∙ sym (inducedFun-EM-comp (rIncl⨂ unit) β n y)
    ∙ cong (λ f → inducedFun-EM f n y) action-hom
    ∙ inducedFun-EM-id n y

  pointed : (n : ℕ) → Cup.right 0 n unit ≡ id∙ (EM∙ D n)
  pointed n = →∙Homogeneous≡ (isHomogeneousEM {G = D} n) (funExt (value n))

  ordinary : (B : Type) (n : ℕ) (y : Cohomology.coHom n D B)
    → Ordinary.Operation.cup B C D D β 0 n ST.∣ (λ _ → unit) ∣₂ y ≡ y
  ordinary B n = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ y → cong ST.∣_∣₂ (funExt λ b → value n (y b)))
