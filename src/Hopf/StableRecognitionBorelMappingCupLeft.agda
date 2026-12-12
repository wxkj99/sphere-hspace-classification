{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingCupLeft where

-- A uniform second-variable cup coordinate, including fixed left
-- degree zero. The decoder does not depend on the fixed cochain.
-- At group level it is the original EM degree cast followed by the
-- selected coefficient GroupIso.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup using (AbGroup→Group)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Algebra.Group.Morphisms using (GroupHom)
open import Cubical.Algebra.Group.MorphismProperties using (compGroupHom; GroupIso→GroupHom)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→)
open import Cubical.Homotopy.Group.Base using (πGr; πHom)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionBorelMappingCupZeroLeft as Zero
import Hopf.StableRecognitionBorelMappingCupPositiveLeft as Positive
import Hopf.StableRecognitionBorelMappingCupSelected as Selected

module At (A : Type) where
  private
    module M = Mapping.At A
    module S = Selected.At A

  cup : (d : ℕ) → (A → EM ℤ/2 d) → (q : ℕ)
    → Mapping.Mapping A q →∙ Mapping.Mapping A (d +' q)
  fst (cup d c q) f a = Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = d} {m = q} (c a) (f a)
  snd (cup d c q) = funExt λ a → Raw.⌣ₖ-0ₖ {G'' = ℤ/2Ring} d q (c a)

  high-degree : (d k q : ℕ)
    → d +' Mapping.height k q ≡ Mapping.height k (d +' q)
  high-degree zero k q = refl
  high-degree (suc m) k q = S.Left.high-degree m (λ _ → 0ₖ (suc m)) k q

  decode : (d k q : ℕ)
    → (Ω^ k) (Mapping.Mapping A (d +' Mapping.height k q))
      →∙ Mapping.Mapping A (d +' q)
  decode zero k q = ≃∙map (M.coordinates∙ k q)
  decode (suc m) k q = Positive.At.target-decode A m (λ _ → 0ₖ (suc m)) k q

  opaque
    selected : (d k q : ℕ)
      → decode d k q ≡ ≃∙map (M.coordinates∙ k (d +' q))
        ∘∙ Ω^→ k (S.cast (high-degree d k q))
    selected zero k q = sym
      (cong (≃∙map (M.coordinates∙ k q) ∘∙_)
          (S.loops-cast-refl k (Mapping.height k q))
       ∙ ∘∙-idˡ (≃∙map (M.coordinates∙ k q)))
    selected (suc m) k q = S.Left.target-selected m (λ _ → 0ₖ (suc m)) k q

    finite-square : (d : ℕ) (c : A → EM ℤ/2 d) (k q : ℕ)
      → decode d k q ∘∙ Ω^→ k (cup d c (Mapping.height k q))
        ≡ cup d c q ∘∙ ≃∙map (M.coordinates∙ k q)
    finite-square zero c k q = Zero.At.finite-square A c k q
    finite-square (suc m) c k q = Positive.At.finite-square A m c k q
      ∙ cong (cup (suc m) c q ∘∙_) (Positive.At.source-selected A m c k q)

  coefficient-cup : (d : ℕ) (c : A → EM ℤ/2 d) (k q : ℕ)
    (x : ST.∥ typ ((Ω^ k) (Mapping.Mapping A (Mapping.height k q))) ∥₂)
    → ST.map (fst (decode d k q))
        (ST.map (fst (Ω^→ k (cup d c (Mapping.height k q)))) x)
      ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = d} {m = q}
          ST.∣ c ∣₂ (Iso.fun (M.coordinates k q) x)
  coefficient-cup d c k q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (finite-square d c k q)) p))

  coefficient-hom : (d j q : ℕ)
    → GroupHom
      (πGr (suc j) (Mapping.Mapping A (d +' Mapping.height (suc (suc j)) q)))
      (AbGroup→Group (Cohomology.coHomGr (d +' q) ℤ/2 A))
  coefficient-hom d j q = compGroupHom
    (πHom (suc j) (S.cast (high-degree d (suc (suc j)) q)))
    (GroupIso→GroupHom (M.coefficientGroupIso (suc j) (d +' q)))

  opaque
    hom-native : (d j q : ℕ)
      (x : fst (πGr (suc j)
        (Mapping.Mapping A (d +' Mapping.height (suc (suc j)) q))))
      → fst (coefficient-hom d j q) x
        ≡ ST.map (fst (decode d (suc (suc j)) q)) x
    hom-native d j q = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂
        (sym (funExt⁻ (cong fst (selected d (suc (suc j)) q)) p)))

    hom-cup : (d : ℕ) (c : A → EM ℤ/2 d) (j q : ℕ)
      (y : fst (πGr (suc j) (Mapping.Mapping A (Mapping.height (suc (suc j)) q))))
      → fst (coefficient-hom d j q)
          (fst (πHom (suc j) (cup d c (Mapping.height (suc (suc j)) q))) y)
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = d} {m = q}
            ST.∣ c ∣₂ (Iso.fun (M.coordinates (suc (suc j)) q) y)
    hom-cup d c j q y = hom-native d j q
        (fst (πHom (suc j) (cup d c (Mapping.height (suc (suc j)) q))) y)
      ∙ coefficient-cup d c (suc (suc j)) q y
