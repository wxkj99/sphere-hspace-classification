{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionMappingCupLooping where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.Pointed.Homogeneous
open import Cubical.Data.Nat using (ℕ; zero; suc; module PlusBis)
open PlusBis using (_+'_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.Loopspace using (Ω; Ω→)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM)
open import Cubical.Homotopy.EilenbergMacLane.Properties
  using (EM→ΩEM+1; EM→ΩEM+1∙; isHomogeneousEM)
import Cubical.Homotopy.EilenbergMacLane.CupProduct as Cup
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionIteratedPointedNaturality as Iterated

opaque
  -- The same elementary pointed-loop calculation used in the library's
  -- cup suspension comparison, isolated from its spectrum dependencies.
  strict-loop-action : {X : Pointed₀} {Y : Type}
    (f : typ X → Y) (p : pt X ≡ pt X)
    → fst (Ω→ {A = X} {B = Y , f (pt X)} (f , refl)) p ≡ cong f p
  strict-loop-action f p i j =
    doubleCompPath-filler refl (cong f p) refl (~ i) j

module At (A : Type) where

  -- This is the actual pointwise EM loop-encoding map.  The second
  -- component records the specified encoding of the zero cochain.
  raise : (q : ℕ) → Mapping.Mapping A q →∙ Ω (Mapping.Mapping A (suc q))
  fst (raise q) f i x = EM→ΩEM+1 q (f x) i
  snd (raise q) j i x = snd (EM→ΩEM+1∙ q) j i

  opaque
    selected-raise : (q : ℕ)
      → raise q ≡ ≃∙map (invEquiv∙ (Mapping.At.step A q))
    selected-raise q = →∙Homogeneous≡ (isHomogeneousPath _ _) refl

  module Right (m : ℕ) (c : A → EM ℤ/2 (suc m)) where

    Target : ℕ → Pointed₀
    Target q = Mapping.Mapping A (q +' suc m)

    cup : (q : ℕ) → Mapping.Mapping A q →∙ Target q
    fst (cup q) f x = Cup._⌣ₖ_ {G'' = ℤ/2Ring}
      {n = q} {m = suc m} (f x) (c x)
    snd (cup q) = funExt λ x → Cup.0ₖ-⌣ₖ
      {G'' = ℤ/2Ring} q (suc m) (c x)

    target-raise : (q : ℕ) → Target q →∙ Ω (Target (suc q))
    target-raise zero = raise (suc m)
    target-raise (suc q) = raise (suc q +' suc m)

    -- The upper cup has a strict left basepoint.  It is identified
    -- below with the canonical cup, including its canonical point path.
    upper : (q : ℕ) → Mapping.Mapping A (suc q) →∙ Target (suc q)
    upper zero = (λ f x → Cup._⌣ₖ_ {G'' = ℤ/2Ring}
      {n = 1} {m = suc m} (f x) (c x)) , refl
    upper (suc q) = (λ f x → Cup._⌣ₖ_ {G'' = ℤ/2Ring}
      {n = suc (suc q)} {m = suc m} (f x) (c x)) , refl

    opaque
      upper-canonical : (q : ℕ) → upper q ≡ cup (suc q)
      upper-canonical zero = →∙Homogeneous≡
        (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2} (1 +' suc m))) refl
      upper-canonical (suc q) = →∙Homogeneous≡
        (isHomogeneousPi (λ _ → isHomogeneousEM {G = ℤ/2}
          (suc (suc q) +' suc m))) refl

      strict-square : (q : ℕ)
        → target-raise q ∘∙ cup q ≡ Ω→ (upper q) ∘∙ raise q
      strict-square zero = →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ f →
          (λ j i x → Cup.EM→ΩEM+1-distr⌣ₖ0n
            {G'' = ℤ/2Ring} m (f x) (c x) j i)
          ∙ sym (strict-loop-action (fst (upper zero)) (fst (raise zero) f)))
      strict-square (suc q) = →∙Homogeneous≡ (isHomogeneousPath _ _)
        (funExt λ f →
          (λ j i x → Cup.EM→ΩEM+1-distr⌣ₖ
            {G'' = ℤ/2Ring} q m (f x) (c x) j i)
          ∙ sym (strict-loop-action (fst (upper (suc q))) (fst (raise (suc q)) f)))

      square : (q : ℕ)
        → Ω→ (cup (suc q)) ∘∙ raise q ≡ target-raise q ∘∙ cup q
      square q = cong (λ f → Ω→ f ∘∙ raise q) (sym (upper-canonical q))
        ∙ sym (strict-square q)

    -- Finite compatibility of the specified cochain cup with every
    -- successive EM loop-encoding map.  The q=0 step is included.
    module Finite = Iterated.Natural (Mapping.Mapping A) Target
      raise target-raise cup square

    open Finite public using (lifted; commutes)
