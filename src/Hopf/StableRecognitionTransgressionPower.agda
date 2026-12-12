{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionTransgressionPower where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using
  (ℕ; zero; suc; _+_; _·_; +-assoc; +-comm; ·-identityˡ; ·-distribʳ)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order using (_<_; ≤-refl)
open import Cubical.Data.List.Base using (List)
open import Cubical.HITs.Susp.Base using (Susp)
open import LW.CohBase using (H; cupH; SqH; SqH-top; pullH)
open import Sphere.WhiteheadSquareAxioms using (suspend-class)
open import Hopf.Dimensions using (pow2)
open import Hopf.StableRecognitionIndices using (Weight; rawWord; Gen; gdegree)
open import Hopf.StableRecognition using (K; ι; generator)
open import Hopf.GeometricAdemExpansion using (square; square-in)
import Hopf.RawCompatibility as RC
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionTransgression as Indices
import Hopf.StableRecognitionStep as Step

-- These are powers of genuine cohomology classes, with all degree
-- transports displayed.  The direct sum is only used to prove equality
-- and its homogeneous inclusion reflects equality back into H^d.
module Powers (X : Type) where
  private module T = Total.On X

  cup-square : (d : ℕ) → H d X → H (d + d) X
  cup-square d x = subst (λ t → H t X) (+'≡+ d d) (cupH d d x x)

  dyadic : (s d : ℕ) → H d X → H (pow2 s · d) X
  dyadic zero d x = subst (λ t → H t X) (sym (·-identityˡ d)) x
  dyadic (suc s) d x = subst (λ t → H t X)
    (·-distribʳ (pow2 s) (pow2 s) d)
    (cup-square (pow2 s · d) (dyadic s d x))

  opaque
    square-total : ∀ d (x : H d X)
      → T.embed (square d d x) ≡ T.embed x T.⊗ T.embed x
    square-total d x = cong T.embed (square-in d d ≤-refl x)
      ∙ T.embed-cast (+'≡+ d d ∙ +-comm d d) (SqH d d ≤-refl x)
      ∙ cong T.embed (SqH-top d x)

    normal : ∀ s d (x : H d X)
      → T.embed (dyadic s d x) ≡ T.power (pow2 s) (T.embed x)
    normal zero d x = T.embed-cast (sym (·-identityˡ d)) x
      ∙ sym (T.mul-unit (T.embed x))
    normal (suc s) d x = T.embed-cast (·-distribʳ (pow2 s) (pow2 s) d)
        (cup-square (pow2 s · d) (dyadic s d x))
      ∙ T.embed-cast (+'≡+ (pow2 s · d) (pow2 s · d))
        (cupH (pow2 s · d) (pow2 s · d) (dyadic s d x) (dyadic s d x))
      ∙ cong₂ T._⊗_ (normal s d x) (normal s d x)
      ∙ T.power-add (pow2 s) (pow2 s) (T.embed x)

module At (X : Type) (n : ℕ) (positive : 0 < n) (a : H n X) where
  private
    module T = Total.On X
    module P = Powers X
  module W = Indices.Successor n positive

  value : (w : List ℕ) → H (n + Weight w) X
  value w = RC.eval n (rawWord w) a

  opaque
    step-value : ∀ w → T.embed (value (W.step w))
      ≡ T.embed (value w) T.⊗ T.embed (value w)
    step-value w = T.embed-cast
      (sym (+-assoc n (Weight w) (n + Weight w))
        ∙ cong (n +_) (+-comm (Weight w) (n + Weight w)))
      (square (n + Weight w) (n + Weight w) (value w))
      ∙ P.square-total (n + Weight w) (value w)

    iterated : ∀ s w → T.embed (value (W.Jword s w))
      ≡ T.power (pow2 s) (T.embed (value w))
    iterated zero w = sym (T.mul-unit (T.embed (value w)))
    iterated (suc s) w = step-value (W.Jword s w)
      ∙ cong₂ T._⊗_ (iterated s w) (iterated s w)
      ∙ T.power-add (pow2 s) (pow2 s) (T.embed (value w))

    power-value : ∀ s w
      → subst (λ d → H d X) (W.transgression-degree s w)
          (value (W.Jword s w))
      ≡ P.dyadic s (n + Weight w) (value w)
    power-value s w = T.injective
      (T.embed-cast (W.transgression-degree s w) (value (W.Jword s w))
        ∙ iterated s w ∙ sym (P.normal s (n + Weight w) (value w)))

-- The higher class is the same Sq word at K_(n+1).  Its cohomology
-- suspension is the power just identified in K_n; no Serre page or
-- existence of a transgression is assumed in this statement.
module Successor (n : ℕ) (positive : 0 < n) where
  private
    module W = Indices.Successor n positive
    module V = At (K n) n positive (ι n)
    module P = Powers (K n)
    module C = Step.Comparison n

  higher-class : (s : ℕ) (x : Gen n)
    → H (suc (pow2 s · gdegree x)) (K (suc n))
  higher-class s x = subst (λ d → H d (K (suc n)))
    (cong suc (W.transgression-degree s (fst x)))
    (RC.eval (suc n) (rawWord (W.Jword s (fst x))) (ι (suc n)))

  opaque
    suspension-power : ∀ s (x : Gen n)
      → pullH (suc (pow2 s · gdegree x)) C.cmp (higher-class s x)
      ≡ suspend-class (pow2 s · gdegree x) (P.dyadic s (gdegree x) (generator x))
    suspension-power s x = sym (substCommSlice
        (λ d → H d (K (suc n))) (λ d → H d (Susp (K n)))
        (λ d → pullH d C.cmp) (cong suc degree) high)
      ∙ cong (subst (λ d → H d (Susp (K n))) (cong suc degree))
        (C.commute (rawWord (W.Jword s (fst x))))
      ∙ suspension-cast degree (V.value (W.Jword s (fst x)))
      ∙ cong (suspend-class (pow2 s · gdegree x)) (V.power-value s (fst x))
      where
      degree : n + Weight (W.Jword s (fst x)) ≡ pow2 s · gdegree x
      degree = W.transgression-degree s (fst x)
      high : H (suc n + Weight (W.Jword s (fst x))) (K (suc n))
      high = RC.eval (suc n) (rawWord (W.Jword s (fst x))) (ι (suc n))
      suspension-cast : ∀ {d e} (p : d ≡ e) (b : H d (K n))
        → subst (λ j → H j (Susp (K n))) (cong suc p) (suspend-class d b)
          ≡ suspend-class e (subst (λ j → H j (K n)) p b)
      suspension-cast p b = fromPathP
        (λ i → suspend-class (p i) (subst-filler (λ j → H j (K n)) p b i))
