{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingCupPositiveLeft where

-- The second loop block for a positive fixed LEFT cochain is reduced
-- to the proved first-variable EM square by the actual F2 pointwise
-- commutativity theorem. Both degree casts are explicit.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_; +'-comm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (⌣ₖ-commℤ/2)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCupLooping as Looping
import Hopf.StableRecognitionMappingCupCoordinates as Coordinates
import Hopf.StableRecognitionBorelMappingSmashSecond as First

module At (A : Type) (m : ℕ) (c : A → EM ℤ/2 (suc m)) where
  private
    module M = Mapping.At A
    module C = First.At A m
    module R = Looping.At.Right A m c
    module Z = Coordinates.At A m (λ _ → 0ₖ (suc m))

  cast : {a b : ℕ} → a ≡ b → Mapping.Mapping A a →∙ Mapping.Mapping A b
  fst (cast degree) f x = subst (EM ℤ/2) degree (f x)
  snd (cast degree) = funExt λ x → Cohomology.subst-EM-0ₖ degree

  cup : (q : ℕ) → Mapping.Mapping A q →∙ Mapping.Mapping A (suc m +' q)
  fst (cup q) f x = Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = suc m} {m = q} (c x) (f x)
  snd (cup q) = funExt λ x → Raw.⌣ₖ-0ₖ {G'' = ℤ/2Ring} (suc m) q (c x)

  opaque
    swap-forward : (q : ℕ)
      → cast (+'-comm q (suc m)) ∘∙ R.cup q ≡ cup q
    swap-forward q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (suc m +' q)))
      (funExt λ f → funExt λ x → sym (⌣ₖ-commℤ/2 (suc m) q (c x) (f x)))

    swap-back : (q : ℕ)
      → cast (+'-comm (suc m) q) ∘∙ cup q ≡ R.cup q
    swap-back q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (q +' suc m)))
      (funExt λ f → funExt λ x → sym (⌣ₖ-commℤ/2 q (suc m) (f x) (c x)))

  source-decode : (k q : ℕ)
    → (Ω^ k) (Mapping.Mapping A (Mapping.height k q)) →∙ Mapping.Mapping A q
  source-decode = C.source-decode

  target-decode : (k q : ℕ)
    → (Ω^ k) (Mapping.Mapping A (suc m +' Mapping.height k q))
      →∙ Mapping.Mapping A (suc m +' q)
  target-decode k q = cast (+'-comm q (suc m)) ∘∙
    (C.target-decode k q ∘∙ Ω^→ k (cast (+'-comm (suc m) (Mapping.height k q))))

  opaque
    source-selected : (k q : ℕ)
      → source-decode k q ≡ ≃∙map (M.coordinates∙ k q)
    source-selected k q = fromPathP (Z.source-coordinate k q)

    finite-square : (k q : ℕ)
      → target-decode k q ∘∙ Ω^→ k (cup (Mapping.height k q))
        ≡ cup q ∘∙ source-decode k q
    finite-square k q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (suc m +' q)))
      (funExt λ p →
        cong (fst (cast (+'-comm q (suc m))))
          (cong (fst (C.target-decode k q))
            (funExt⁻ (cong fst
              (sym (Ω^→∘∙ k (cast (+'-comm (suc m) (Mapping.height k q)))
                 (cup (Mapping.height k q)))
               ∙ cong (Ω^→ k) (swap-back (Mapping.height k q)))) p)
           ∙ funExt⁻ (cong fst (C.native-square c k q)) p)
        ∙ funExt⁻ (cong fst (swap-forward q)) (fst (source-decode k q) p))

  coefficient-cup : (k q : ℕ)
    (x : ST.∥ typ ((Ω^ k) (Mapping.Mapping A (Mapping.height k q))) ∥₂)
    → ST.map (fst (target-decode k q))
        (ST.map (fst (Ω^→ k (cup (Mapping.height k q)))) x)
      ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = suc m} {m = q}
          ST.∣ c ∣₂ (Iso.fun (M.coordinates k q) x)
  coefficient-cup k q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂
      (funExt⁻ (cong fst (finite-square k q)) p
       ∙ cong (fst (cup q)) (funExt⁻ (cong fst (source-selected k q)) p)))
