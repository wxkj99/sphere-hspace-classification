{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingCupZeroLeft where

-- The degree-zero left cochain acts on the genuine EM mapping type.
-- Its compatibility with all selected finite loop coordinates includes
-- the transition from degree zero to degree one.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; EMFun-EM→ΩEM+1; isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Raw
import Cubical.Homotopy.EilenbergMacLane.CupProductTensor as Tensor
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCupLooping as Looping
import Hopf.StableRecognitionMappingCupCoordinates as Coordinates

opaque
  scalar-raise-zero : (x y : EM ℤ/2 0)
    → EM→ΩEM+1 0 (Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = 0} {m = 0} x y)
      ≡ (λ i → Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = 0} {m = 1}
          x (EM→ΩEM+1 0 y i))
  scalar-raise-zero x y = refl

  scalar-raise-positive : (q : ℕ) (x : EM ℤ/2 0) (y : EM ℤ/2 (suc q))
    → EM→ΩEM+1 (suc q)
        (Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = 0} {m = suc q} x y)
      ≡ (λ i → Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = 0} {m = suc (suc q)}
          x (EM→ΩEM+1 (suc q) y i))
  scalar-raise-positive q x y =
    EMFun-EM→ΩEM+1 (suc q) (Tensor._⌣ₖ_ {n = 0} {m = suc q} x y)
    ∙ cong (cong (Raw.EMTensorMult {G'' = ℤ/2Ring} (suc (suc q))))
        (Tensor.EM→ΩEM+1-distr₀ₙ q x y)

module At (A : Type) (c : A → EM ℤ/2 0) where
  private
    module M = Mapping.At A
    raise = Looping.At.raise A

  cup : (q : ℕ) → Mapping.Mapping A q →∙ Mapping.Mapping A q
  fst (cup q) f a = Raw._⌣ₖ_ {G'' = ℤ/2Ring} {n = 0} {m = q} (c a) (f a)
  snd (cup q) = funExt λ a → Raw.⌣ₖ-0ₖ {G'' = ℤ/2Ring} 0 q (c a)

  private
    upper : (q : ℕ) → Mapping.Mapping A (suc q) →∙ Mapping.Mapping A (suc q)
    upper zero = (λ f a → Raw._⌣ₖ_ {G'' = ℤ/2Ring}
      {n = 0} {m = 1} (c a) (f a)) , refl
    upper (suc q) = (λ f a → Raw._⌣ₖ_ {G'' = ℤ/2Ring}
      {n = 0} {m = suc (suc q)} (c a) (f a)) , refl

    upper-canonical : (q : ℕ) → upper q ≡ cup (suc q)
    upper-canonical zero = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} 1)) refl
    upper-canonical (suc q) = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (suc (suc q)))) refl

    strict-square : (q : ℕ)
      → raise q ∘∙ cup q ≡ Ω→ (upper q) ∘∙ raise q
    strict-square zero = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ f →
        (λ j i a → scalar-raise-zero (c a) (f a) j i)
        ∙ sym (Looping.strict-loop-action (fst (upper zero)) (fst (raise zero) f)))
    strict-square (suc q) = →∙Homogeneous≡ (isHomogeneousPath _ _)
      (funExt λ f →
        (λ j i a → scalar-raise-positive q (c a) (f a) j i)
        ∙ sym (Looping.strict-loop-action (fst (upper (suc q))) (fst (raise (suc q)) f)))

  opaque
    encode-square : (q : ℕ)
      → Ω→ (cup (suc q)) ∘∙ raise q ≡ raise q ∘∙ cup q
    encode-square q = cong (λ h → Ω→ h ∘∙ raise q) (sym (upper-canonical q))
      ∙ sym (strict-square q)

    decode-square : (q : ℕ)
      → ≃∙map (M.step q) ∘∙ Ω→ (cup (suc q)) ≡ cup q ∘∙ ≃∙map (M.step q)
    decode-square q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} q))
      (funExt (Coordinates.inverse-natural (M.stepIso q) (M.stepIso q)
        (fst (cup q)) (fst (Ω→ (cup (suc q))))
        (funExt⁻ (cong fst (encode-square q)))))

    finite-square : (k q : ℕ)
      → ≃∙map (M.coordinates∙ k q) ∘∙ Ω^→ k (cup (Mapping.height k q))
        ≡ cup q ∘∙ ≃∙map (M.coordinates∙ k q)
    finite-square zero q = ∘∙-idʳ (cup q) ∙ sym (∘∙-idˡ (cup q))
    finite-square (suc k) q =
      ∘∙-assoc (≃∙map (M.step q)) (Ω→ (≃∙map (M.coordinates∙ k (suc q))))
        (Ω→ (Ω^→ k (cup (Mapping.height k (suc q)))))
      ∙ cong (≃∙map (M.step q) ∘∙_)
          (sym (Ω→∘∙ (≃∙map (M.coordinates∙ k (suc q)))
             (Ω^→ k (cup (Mapping.height k (suc q)))))
           ∙ cong Ω→ (finite-square k (suc q))
           ∙ Ω→∘∙ (cup (suc q)) (≃∙map (M.coordinates∙ k (suc q))))
      ∙ sym (∘∙-assoc (≃∙map (M.step q)) (Ω→ (cup (suc q)))
          (Ω→ (≃∙map (M.coordinates∙ k (suc q)))))
      ∙ cong (_∘∙ Ω→ (≃∙map (M.coordinates∙ k (suc q)))) (decode-square q)
      ∙ ∘∙-assoc (cup q) (≃∙map (M.step q))
          (Ω→ (≃∙map (M.coordinates∙ k (suc q))))

  coefficient-cup : (k q : ℕ)
    (x : ST.∥ typ ((Ω^ k) (Mapping.Mapping A (Mapping.height k q))) ∥₂)
    → Iso.fun (M.coordinates k q) (ST.map (fst (Ω^→ k (cup (Mapping.height k q)))) x)
      ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = 0} {m = q}
          ST.∣ c ∣₂ (Iso.fun (M.coordinates k q) x)
  coefficient-cup k q = ST.elim (λ _ → ST.isSetPathImplicit)
    (λ p → cong ST.∣_∣₂ (funExt⁻ (cong fst (finite-square k q)) p))
