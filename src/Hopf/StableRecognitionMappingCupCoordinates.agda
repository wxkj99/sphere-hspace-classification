{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionMappingCupCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCupLooping as Looping
import Cubical.HITs.SetTruncation as ST
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup

opaque
  inverse-natural : {A B C D : Type} (e : Iso A C) (e' : Iso B D)
    (f : C → D) (g : A → B)
    (square : (x : C) → g (Iso.inv e x) ≡ Iso.inv e' (f x))
    (x : A) → Iso.fun e' (g x) ≡ f (Iso.fun e x)
  inverse-natural e e' f g square x =
    cong (λ z → Iso.fun e' (g z)) (sym (Iso.ret e x))
    ∙ cong (Iso.fun e') (square (Iso.fun e x))
    ∙ Iso.sec e' (f (Iso.fun e x))

module At (A : Type) (m : ℕ) (c : A → EM ℤ/2 (suc m)) where
  module M = Mapping.At A
  module R = Looping.At.Right A m c

  decode-step : (q : ℕ) → Ω (R.Target (suc q)) →∙ R.Target q
  decode-step zero = ≃∙map (M.step (suc m))
  decode-step (suc q) = ≃∙map (M.step (suc q +' suc m))

  opaque
    square-value : (q : ℕ) (p : typ (Ω (Mapping.Mapping A (suc q))))
      → fst (decode-step q) (fst (Ω→ (R.cup (suc q))) p)
        ≡ fst (R.cup q) (fst (≃∙map (M.step q)) p)
    square-value zero = inverse-natural (M.stepIso zero) (M.stepIso (suc m))
      (fst (R.cup zero)) (fst (Ω→ (R.cup 1)))
      (funExt⁻ (cong fst (R.square zero)))
    square-value (suc q) = inverse-natural (M.stepIso (suc q))
      (M.stepIso (suc q +' suc m))
      (fst (R.cup (suc q))) (fst (Ω→ (R.cup (suc (suc q)))))
      (funExt⁻ (cong fst (R.square (suc q))))

    square : (q : ℕ)
      → decode-step q ∘∙ Ω→ (R.cup (suc q)) ≡ R.cup q ∘∙ ≃∙map (M.step q)
    square q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (q +' suc m)))
      (funExt (square-value q))

  source-decode : (k q : ℕ) → R.Finite.S.Raised k q →∙ Mapping.Mapping A q
  source-decode zero q = id∙ (Mapping.Mapping A q)
  source-decode (suc k) q = ≃∙map (M.step q) ∘∙ Ω→ (source-decode k (suc q))

  target-decode : (k q : ℕ) → R.Finite.T.Raised k q →∙ R.Target q
  target-decode zero q = id∙ (R.Target q)
  target-decode (suc k) q = decode-step q ∘∙ Ω→ (target-decode k (suc q))

  opaque
    decode-natural : (k q : ℕ)
      → target-decode k q ∘∙ R.lifted k q ≡ R.cup q ∘∙ source-decode k q
    decode-natural zero q = ∘∙-idʳ (R.cup q) ∙ sym (∘∙-idˡ (R.cup q))
    decode-natural (suc k) q =
      ∘∙-assoc (decode-step q) (Ω→ (target-decode k (suc q)))
        (Ω→ (R.lifted k (suc q)))
      ∙ cong (decode-step q ∘∙_)
        (sym (Ω→∘∙ (target-decode k (suc q)) (R.lifted k (suc q)))
         ∙ cong Ω→ (decode-natural k (suc q))
         ∙ Ω→∘∙ (R.cup (suc q)) (source-decode k (suc q)))
      ∙ sym (∘∙-assoc (decode-step q) (Ω→ (R.cup (suc q)))
        (Ω→ (source-decode k (suc q))))
      ∙ cong (_∘∙ Ω→ (source-decode k (suc q))) (square q)
      ∙ ∘∙-assoc (R.cup q) (≃∙map (M.step q)) (Ω→ (source-decode k (suc q)))

  source-shape : (k q : ℕ)
    → R.Finite.S.Raised k q ≡ (Ω^ k) (Mapping.Mapping A (Mapping.height k q))
  source-shape zero q = refl
  source-shape (suc k) q = cong Ω (source-shape k (suc q))

  -- The source decoder is the exact selected coefficient coordinate,
  -- before rewriting the finite height to its arithmetic expression.
  source-coordinate : (k q : ℕ)
    → PathP (λ i → source-shape k q i →∙ Mapping.Mapping A q)
      (source-decode k q) (≃∙map (M.coordinates∙ k q))
  source-coordinate zero q = refl
  source-coordinate (suc k) q i =
    ≃∙map (M.step q) ∘∙ Ω→ (source-coordinate k (suc q) i)

  target-shape : (k q : ℕ)
    → R.Finite.T.Raised k q
      ≡ (Ω^ k) (Mapping.Mapping A (Mapping.height k (q +' suc m)))
  target-shape zero q = refl
  target-shape (suc k) zero = cong Ω (target-shape k 1)
  target-shape (suc k) (suc q) = cong Ω (target-shape k (suc (suc q)))

  target-coordinate : (k q : ℕ)
    → PathP (λ i → target-shape k q i →∙ R.Target q)
      (target-decode k q) (≃∙map (M.coordinates∙ k (q +' suc m)))
  target-coordinate zero q = refl
  target-coordinate (suc k) zero i =
    ≃∙map (M.step (suc m)) ∘∙ Ω→ (target-coordinate k 1 i)
  target-coordinate (suc k) (suc q) i =
    ≃∙map (M.step (suc q +' suc m))
      ∘∙ Ω→ (target-coordinate k (suc (suc q)) i)

  -- Passing to classes uses these exact two selected coordinates.
  -- No representative is chosen and no ring-map property is assumed.
  coefficient-cup : (k q : ℕ) (x : ST.∥ typ (R.Finite.S.Raised k q) ∥₂)
    → ST.map (fst (target-decode k q)) (ST.map (fst (R.lifted k q)) x)
      ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = q} {m = suc m}
        (ST.map (fst (source-decode k q)) x) ST.∣ c ∣₂
  coefficient-cup k q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (decode-natural k q)) p))
