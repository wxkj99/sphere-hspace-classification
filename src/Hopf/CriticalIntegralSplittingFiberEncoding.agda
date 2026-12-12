{-# OPTIONS --lossy-unification #-}
module Hopf.CriticalIntegralSplittingFiberEncoding where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous using (→∙Homogeneous≡; isHomogeneousPath)
open import Cubical.Foundations.Equiv using (_≃_; retEq)
open import Cubical.Foundations.Isomorphism using (Iso; isoToEquiv)
open import Cubical.Foundations.Path using (flipSquare; sym≡flipSquare)
open import Cubical.Data.Nat using (ℕ; suc; _+_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Homotopy.Loopspace using (Ω; Ω→; Ω→∘; Ω≃∙)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM∙; 0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Properties using (Iso-EM-ΩEM+1; EM→ΩEM+1-0ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (symConst-ℤ/2)
open import LW.CohBase using (H; pullH)
open import Hopf.LoopingAction using (τ; τ-pointed)
import Hopf.CriticalLoopBoundary as Boundary
import Hopf.CriticalIntegralLoopCompatible as Maps

field-loop : ∀ n → Iso (typ (EM∙ ℤ/2 n)) (typ (Ω (EM∙ ℤ/2 (suc n))))
field-loop = Iso-EM-ΩEM+1 {G = ℤ/2}
field-loop∙ : ∀ n → EM∙ ℤ/2 n ≃∙ Ω (EM∙ ℤ/2 (suc n))
field-loop∙ n = isoToEquiv (field-loop n) , EM→ΩEM+1-0ₖ n
encode : ∀ n → EM∙ ℤ/2 n →∙ Ω (EM∙ ℤ/2 (suc n))
encode n = ≃∙map (field-loop∙ n)
decode : ∀ n → Ω (EM∙ ℤ/2 (suc n)) →∙ EM∙ ℤ/2 n
decode n = ≃∙map (invEquiv∙ (field-loop∙ n))

first : ∀ n → Maps.Column n →∙ EM∙ ℤ/2 (n + 3)
first n = fst , refl
last : ∀ n → Maps.Column n →∙ EM∙ ℤ/2 (n + 4)
last n = snd , refl

opaque
  projection-first : ∀ n → Ω→ (first (suc n)) ∘∙ Maps.E n ≡ encode (n + 3) ∘∙ first n
  projection-first n = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ z → sym (λ i → doubleCompPath-filler refl (Iso.fun (field-loop (n + 3)) (fst z)) refl i))
  projection-last : ∀ n → Ω→ (last (suc n)) ∘∙ Maps.E n ≡ encode (n + 4) ∘∙ last n
  projection-last n = →∙Homogeneous≡ (isHomogeneousPath _ _)
    (funExt λ z → sym (λ i → doubleCompPath-filler refl (Iso.fun (field-loop (n + 4)) (snd z)) refl i))

  lower-first : ∀ n → pullH (n + 3) (fst (Maps.E n))
    (τ (Maps.Column (suc n)) (n + 3) ST.∣ fst (first (suc n)) ∣₂)
    ≡ ST.∣ fst (first n) ∣₂
  lower-first n = cong (pullH (n + 3) (fst (Maps.E n)))
      (τ-pointed (Maps.Column (suc n)) (n + 3) (first (suc n)))
    ∙ cong ST.∣_∣₂ (funExt λ z → cong (Iso.inv (field-loop (n + 3)))
        (cong (λ f → fst f z) (projection-first n)) ∙ Iso.ret (field-loop (n + 3)) (fst z))
  lower-last : ∀ n → pullH (n + 4) (fst (Maps.E n))
    (τ (Maps.Column (suc n)) (n + 4) ST.∣ fst (last (suc n)) ∣₂)
    ≡ ST.∣ fst (last n) ∣₂
  lower-last n = cong (pullH (n + 4) (fst (Maps.E n)))
      (τ-pointed (Maps.Column (suc n)) (n + 4) (last (suc n)))
    ∙ cong ST.∣_∣₂ (funExt λ z → cong (Iso.inv (field-loop (n + 4)))
        (cong (λ f → fst f z) (projection-last n)) ∙ Iso.ret (field-loop (n + 4)) (snd z))

opaque
  double-equivalence : ∀ n → typ (Ω (Ω (EM∙ ℤ/2 (suc (suc n))))) ≃ typ (EM∙ ℤ/2 n)
  double-equivalence n = fst (compEquiv∙ (Ω≃∙ (invEquiv∙ (field-loop∙ (suc n))))
    (invEquiv∙ (field-loop∙ n)))
double-decode : ∀ n → typ (Ω (Ω (EM∙ ℤ/2 (suc (suc n))))) → typ (EM∙ ℤ/2 n)
double-decode n = fst (double-equivalence n)
double-encode : ∀ n → typ (EM∙ ℤ/2 n) → typ (Ω (Ω (EM∙ ℤ/2 (suc (suc n)))))
double-encode n z = fst (Ω→ (encode (suc n))) (fst (encode n) z)

opaque
  unfolding double-equivalence
  loop-inverse : ∀ n (g : typ (Ω (EM∙ ℤ/2 n)))
    → fst (Ω→ (decode n)) (fst (Ω→ (encode n)) g) ≡ g
  loop-inverse n g = sym (Ω→∘ (decode n) (encode n) g)
    ∙ cong (λ f → fst (Ω→ f) g) (fst (≃∙→ret/sec∙ (field-loop∙ n)))
    ∙ sym (λ i → doubleCompPath-filler refl g refl i)

  double-ret : ∀ n z → double-decode n (double-encode n z) ≡ z
  double-ret n z = cong (fst (decode n)) (loop-inverse (suc n) (fst (encode n) z))
    ∙ retEq (fst (field-loop∙ n)) z

  double-sign : ∀ n z → flipSquare (double-encode n z) ≡ double-encode n z
  double-sign n z = sym (sym≡flipSquare (double-encode n z))
    ∙ sym (Boundary.reverse (encode (suc n)) (fst (encode n) z))
    ∙ cong (fst (Ω→ (encode (suc n)))) (sym (symConst-ℤ/2 (suc n) (0ₖ (suc n)) (fst (encode n) z)))

  first-double : (z : typ (Maps.Column 1))
    → fst (Ω→ (Ω→ (first 3))) (fst (Ω→ (Maps.E 2)) (fst (Maps.E 1) z))
      ≡ double-encode 4 (fst z)
  first-double z = sym (Ω→∘ (Ω→ (first 3)) (Maps.E 2) (fst (Maps.E 1) z))
    ∙ cong (λ f → fst (Ω→ f) (fst (Maps.E 1) z)) (projection-first 2)
    ∙ Ω→∘ (encode 5) (first 2) (fst (Maps.E 1) z)
    ∙ cong (fst (Ω→ (encode 5))) (cong (λ f → fst f z) (projection-first 1))

  first-decoded : (z : typ (Maps.Column 1))
    → double-decode 4 (flipSquare
        (fst (Ω→ (Ω→ (first 3))) (fst (Ω→ (Maps.E 2)) (fst (Maps.E 1) z)))) ≡ fst z
  first-decoded z = cong (λ g → double-decode 4 (flipSquare g)) (first-double z)
    ∙ cong (double-decode 4) (double-sign 4 (fst z)) ∙ double-ret 4 (fst z)
