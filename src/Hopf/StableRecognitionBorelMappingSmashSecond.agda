{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingSmashSecond where

-- Decode the FIRST adjoint as a pointed map in the SECOND input, then
-- take any finite number of right loops. This keeps the loop order
-- fixed; no coordinate permutation or sign is silently discarded.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCupLooping as Looping
import Hopf.StableRecognitionMappingCupCoordinates as Coordinates
import Hopf.StableRecognitionPointedMappingLoops as Adjoint
import Hopf.StableRecognitionBorelMappingSmashCup as Native

module At (A : Type) (m : ℕ) where
  private
    right-zero : A → EM ℤ/2 (suc m)
    right-zero _ = 0ₖ (suc m)
    module M = Mapping.At A
    module C (c : A → EM ℤ/2 (suc m)) = Coordinates.At A m c
    module R (c : A → EM ℤ/2 (suc m)) = Looping.At.Right A m c
    module C₀ = C right-zero

    source-independent : (c : A → EM ℤ/2 (suc m)) (k q : ℕ)
      → C.source-decode c k q ≡ C₀.source-decode k q
    source-independent c zero q = refl
    source-independent c (suc k) q = cong (≃∙map (M.step q) ∘∙_)
      (cong Ω→ (source-independent c k (suc q)))

    target-independent : (c : A → EM ℤ/2 (suc m)) (k q : ℕ)
      → C.target-decode c k q ≡ C₀.target-decode k q
    target-independent c zero q = refl
    target-independent c (suc k) zero = cong (≃∙map (M.step (suc m)) ∘∙_)
      (cong Ω→ (target-independent c k 1))
    target-independent c (suc k) (suc q) = cong (≃∙map (M.step (suc q +' suc m)) ∘∙_)
      (cong Ω→ (target-independent c k (suc (suc q))))

    target-shape = Native.Right.target-terminal A m right-zero

    lifted-shape : (c : A → EM ℤ/2 (suc m)) (k q : ℕ)
      → PathP (λ i → C₀.source-shape k q i →∙ target-shape k q i)
        (R.lifted c k q) (Ω^→ k (R.cup c (Mapping.height k q)))
    lifted-shape c zero q = refl
    lifted-shape c (suc k) q i = Ω→ (lifted-shape c k (suc q) i)

    common-square : (c : A → EM ℤ/2 (suc m)) (k q : ℕ)
      → C₀.target-decode k q ∘∙ R.lifted c k q ≡ R.cup c q ∘∙ C₀.source-decode k q
    common-square c k q = cong (_∘∙ R.lifted c k q) (sym (target-independent c k q))
      ∙ C.decode-natural c k q
      ∙ cong (R.cup c q ∘∙_) (source-independent c k q)

  source-decode : (k q : ℕ)
    → (Ω^ k) (Mapping.Mapping A (Mapping.height k q)) →∙ Mapping.Mapping A q
  source-decode k q = subst (λ X → X →∙ Mapping.Mapping A q)
    (C₀.source-shape k q) (C₀.source-decode k q)

  target-decode : (k q : ℕ)
    → (Ω^ k) (Mapping.Mapping A (Mapping.height k q +' suc m))
      →∙ Mapping.Mapping A (q +' suc m)
  target-decode k q = subst (λ Y → Y →∙ Mapping.Mapping A (q +' suc m))
    (target-shape k q) (C₀.target-decode k q)

  opaque
    native-square : (c : A → EM ℤ/2 (suc m)) (k q : ℕ)
      → target-decode k q ∘∙ Ω^→ k (R.cup c (Mapping.height k q))
        ≡ R.cup c q ∘∙ source-decode k q
    native-square c k q = transport (λ i →
      subst-filler (λ Y → Y →∙ Mapping.Mapping A (q +' suc m))
          (target-shape k q) (C₀.target-decode k q) i
        ∘∙ lifted-shape c k q i
      ≡ R.cup c q ∘∙ subst-filler (λ X → X →∙ Mapping.Mapping A q)
          (C₀.source-shape k q) (C₀.source-decode k q) i)
      (common-square c k q)

  module InDegree (k q : ℕ) where
    private
      module S = Native.At A (Mapping.height k q) (suc m)
      module P = Adjoint.Smash S.X S.Y S.Z S.smash

    decoded-adjoint : typ ((Ω^ k) S.X) → S.Y →∙ Mapping.Mapping A (q +' suc m)
    decoded-adjoint p = target-decode k q ∘∙ fst (P.adjoint k) p

    cup-left : typ ((Ω^ k) S.X) → S.Y →∙ Mapping.Mapping A (q +' suc m)
    fst (cup-left p) c a = Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = q} {m = suc m}
      (fst (source-decode k q) p a) (c a)
    snd (cup-left p) = funExt λ a → Raw.⌣ₖ-0ₖ {G'' = ℤ/2Ring} q (suc m)
      (fst (source-decode k q) p a)

    value : (p : typ ((Ω^ k) S.X)) (c : typ S.Y)
      → fst (decoded-adjoint p) c ≡ fst (cup-left p) c
    value p c = cong (fst (target-decode k q))
        (funExt⁻ (cong fst (Native.Right.first-adjoint A m c k (Mapping.height k q))) p)
      ∙ funExt⁻ (cong fst (native-square c k q)) p

    opaque
      pointed : (p : typ ((Ω^ k) S.X)) → decoded-adjoint p ≡ cup-left p
      pointed p = →∙Homogeneous≡
        (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (q +' suc m)))
        (funExt (value p))

      right-loops : (l : ℕ) (p : typ ((Ω^ k) S.X))
        → Ω^→ l (target-decode k q) ∘∙ Ω^→ l (fst (P.adjoint k) p)
          ≡ Ω^→ l (cup-left p)
      right-loops l p = sym (Ω^→∘∙ l (target-decode k q) (fst (P.adjoint k) p))
        ∙ cong (Ω^→ l) (pointed p)
