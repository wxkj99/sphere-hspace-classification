{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelMappingCupSelected where

-- Identify the explicit second-block decoder with the project's
-- selected EM coefficient coordinate. The only change of degree is
-- the displayed natural-number path; no arbitrary recognition
-- equivalence is substituted for the actual decoder.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Foundations.Transport using (substComposite)
open import Cubical.Foundations.GroupoidLaws using (rUnit)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_; +'-comm)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω; Ω^_; Ω→; Ω^→; Ω^→∘∙)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (isHomogeneousEM)
import Cubical.Cohomology.EilenbergMacLane.Base as Cohomology
import Cubical.Cohomology.EilenbergMacLane.CupProduct as Cup
import Cubical.HITs.SetTruncation as ST
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionMappingCupCoordinates as Coordinates
import Hopf.StableRecognitionBorelMappingSmashCup as Native
import Hopf.StableRecognitionBorelMappingSmashSecond as First
import Hopf.StableRecognitionBorelMappingCupPositiveLeft as Positive

private
  loops-identity : (k : ℕ) (X : Pointed₀)
    → Ω^→ k (id∙ X) ≡ id∙ ((Ω^ k) X)
  loops-identity zero X = refl
  loops-identity (suc k) X = cong Ω→ (loops-identity k X)
    ∙ →∙Homogeneous≡ (isHomogeneousPath _ _) (funExt λ p → sym (rUnit p))

module At (A : Type) where
  private
    module M = Mapping.At A

  cast : {a b : ℕ} → a ≡ b → Mapping.Mapping A a →∙ Mapping.Mapping A b
  fst (cast degree) f x = subst (EM ℤ/2) degree (f x)
  snd (cast degree) = funExt λ x → Cohomology.subst-EM-0ₖ degree

  opaque
    cast-refl : (q : ℕ) → cast (refl {x = q}) ≡ id∙ (Mapping.Mapping A q)
    cast-refl q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} q))
      (funExt λ f → funExt λ x → transportRefl (f x))

    cast-compose : {a b c : ℕ} (p : a ≡ b) (q : b ≡ c)
      → cast q ∘∙ cast p ≡ cast (p ∙ q)
    cast-compose {c = c} p q = →∙Homogeneous≡
      (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} c))
      (funExt λ f → funExt λ x → sym (substComposite (EM ℤ/2) p q (f x)))

    loops-cast-refl : (k q : ℕ)
      → Ω^→ k (cast (refl {x = q})) ≡ id∙ ((Ω^ k) (Mapping.Mapping A q))
    loops-cast-refl k q = cong (Ω^→ k) (cast-refl q)
      ∙ loops-identity k (Mapping.Mapping A q)

    loops-cast-compose : (k : ℕ) {a b c : ℕ} (p : a ≡ b) (q : b ≡ c)
      → Ω^→ k (cast q) ∘∙ Ω^→ k (cast p) ≡ Ω^→ k (cast (p ∙ q))
    loops-cast-compose k p q = sym (Ω^→∘∙ k (cast q) (cast p))
      ∙ cong (Ω^→ k) (cast-compose p q)

    coordinates-cast : (k : ℕ) {q r : ℕ} (p : q ≡ r)
      → cast p ∘∙ ≃∙map (M.coordinates∙ k q)
        ≡ ≃∙map (M.coordinates∙ k r) ∘∙ Ω^→ k (cast (cong (Mapping.height k) p))
    coordinates-cast k {q = q} = J (λ r p →
      cast p ∘∙ ≃∙map (M.coordinates∙ k q)
        ≡ ≃∙map (M.coordinates∙ k r) ∘∙ Ω^→ k (cast (cong (Mapping.height k) p)))
      (cong (_∘∙ ≃∙map (M.coordinates∙ k q)) (cast-refl q)
       ∙ ∘∙-idʳ (≃∙map (M.coordinates∙ k q))
       ∙ sym (cong (≃∙map (M.coordinates∙ k q) ∘∙_)
           (loops-cast-refl k (Mapping.height k q))
          ∙ ∘∙-idˡ (≃∙map (M.coordinates∙ k q))))

    along-domain : (k t : ℕ) {a b : ℕ} (p : a ≡ b)
      (f : (Ω^ k) (Mapping.Mapping A a) →∙ Mapping.Mapping A t)
      (g : (Ω^ k) (Mapping.Mapping A b) →∙ Mapping.Mapping A t)
      → PathP (λ i → (Ω^ k) (Mapping.Mapping A (p i)) →∙ Mapping.Mapping A t) f g
      → f ≡ g ∘∙ Ω^→ k (cast p)
    along-domain k t {a = a} = J (λ b p →
      (f : (Ω^ k) (Mapping.Mapping A a) →∙ Mapping.Mapping A t)
      (g : (Ω^ k) (Mapping.Mapping A b) →∙ Mapping.Mapping A t)
      → PathP (λ i → (Ω^ k) (Mapping.Mapping A (p i)) →∙ Mapping.Mapping A t) f g
      → f ≡ g ∘∙ Ω^→ k (cast p))
      (λ f g h → h ∙ sym
        (cong (g ∘∙_) (loops-cast-refl k a) ∙ ∘∙-idˡ g))

  module Right (m : ℕ) where
    private
      module C = First.At A m
      module Z = Coordinates.At A m (λ _ → 0ₖ (suc m))
      terminal = Native.Right.target-terminal A m (λ _ → 0ₖ (suc m))

    high-degree : (k q : ℕ)
      → Mapping.height k q +' suc m ≡ Mapping.height k (q +' suc m)
    high-degree zero q = refl
    high-degree (suc k) zero = high-degree k 1
    high-degree (suc k) (suc q) = high-degree k (suc (suc q))

    decode-native : (k q : ℕ)
      → (Ω^ k) (Mapping.Mapping A (Mapping.height k q +' suc m))
        →∙ Mapping.Mapping A (q +' suc m)
    decode-native zero q = id∙ (Mapping.Mapping A (q +' suc m))
    decode-native (suc k) zero = ≃∙map (M.step (suc m)) ∘∙ Ω→ (decode-native k 1)
    decode-native (suc k) (suc q) = ≃∙map (M.step (suc q +' suc m))
      ∘∙ Ω→ (decode-native k (suc (suc q)))

    private
      native-path : (k q : ℕ)
        → PathP (λ i → terminal k q i →∙ Mapping.Mapping A (q +' suc m))
          (Z.target-decode k q) (decode-native k q)
      native-path zero q = refl
      native-path (suc k) zero i = ≃∙map (M.step (suc m)) ∘∙ Ω→ (native-path k 1 i)
      native-path (suc k) (suc q) i = ≃∙map (M.step (suc q +' suc m))
        ∘∙ Ω→ (native-path k (suc (suc q)) i)

      coordinate-path : (k q : ℕ)
        → PathP (λ i → (Ω^ k) (Mapping.Mapping A (high-degree k q i))
                         →∙ Mapping.Mapping A (q +' suc m))
          (decode-native k q) (≃∙map (M.coordinates∙ k (q +' suc m)))
      coordinate-path zero q = refl
      coordinate-path (suc k) zero i = ≃∙map (M.step (suc m))
        ∘∙ Ω→ (coordinate-path k 1 i)
      coordinate-path (suc k) (suc q) i = ≃∙map (M.step (suc q +' suc m))
        ∘∙ Ω→ (coordinate-path k (suc (suc q)) i)

    opaque
      native-selected : (k q : ℕ)
        → C.target-decode k q ≡ ≃∙map (M.coordinates∙ k (q +' suc m))
          ∘∙ Ω^→ k (cast (high-degree k q))
      native-selected k q = fromPathP (native-path k q)
        ∙ along-domain k (q +' suc m) (high-degree k q)
          (decode-native k q) (≃∙map (M.coordinates∙ k (q +' suc m))) (coordinate-path k q)

  module Left (m : ℕ) (c : A → EM ℤ/2 (suc m)) where
    private
      module L = Positive.At A m c
      module R = Right m

    high-degree : (k q : ℕ)
      → suc m +' Mapping.height k q ≡ Mapping.height k (suc m +' q)
    high-degree k q = (+'-comm (suc m) (Mapping.height k q) ∙ R.high-degree k q)
      ∙ cong (Mapping.height k) (+'-comm q (suc m))

    opaque
      target-selected : (k q : ℕ)
        → L.target-decode k q ≡ ≃∙map (M.coordinates∙ k (suc m +' q))
          ∘∙ Ω^→ k (cast (high-degree k q))
      target-selected k q = →∙Homogeneous≡
        (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (suc m +' q)))
        (funExt λ p →
          cong (fst (cast (+'-comm q (suc m))))
            (funExt⁻ (cong fst (R.native-selected k q))
              (fst (Ω^→ k (cast (+'-comm (suc m) (Mapping.height k q)))) p))
          ∙ funExt⁻ (cong fst (coordinates-cast k (+'-comm q (suc m))))
              (fst (Ω^→ k (cast (R.high-degree k q)))
                (fst (Ω^→ k (cast (+'-comm (suc m) (Mapping.height k q)))) p))
          ∙ cong (fst (≃∙map (M.coordinates∙ k (suc m +' q))))
              (cong (fst (Ω^→ k (cast (cong (Mapping.height k) (+'-comm q (suc m))))))
                (funExt⁻ (cong fst (loops-cast-compose k
                  (+'-comm (suc m) (Mapping.height k q)) (R.high-degree k q))) p)
               ∙ funExt⁻ (cong fst (loops-cast-compose k
                   (+'-comm (suc m) (Mapping.height k q) ∙ R.high-degree k q)
                   (cong (Mapping.height k) (+'-comm q (suc m))))) p))

    coefficient-cup : (k q : ℕ)
      (x : ST.∥ typ ((Ω^ k) (Mapping.Mapping A (Mapping.height k q))) ∥₂)
      → Iso.fun (M.coordinates k (suc m +' q))
          (ST.map (fst (Ω^→ k (cast (high-degree k q))))
            (ST.map (fst (Ω^→ k (L.cup (Mapping.height k q)))) x))
        ≡ Cup._⌣_ {G'' = ℤ/2Ring} {n = suc m} {m = q}
            ST.∣ c ∣₂ (Iso.fun (M.coordinates k q) x)
    coefficient-cup k q = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ p → cong ST.∣_∣₂
          (sym (funExt⁻ (cong fst (target-selected k q))
            (fst (Ω^→ k (L.cup (Mapping.height k q))) p)))
        ∙ L.coefficient-cup k q ST.∣ p ∣₂)
