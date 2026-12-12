{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalDecoderBlocks where

-- Compose the two ORIGINAL dependent Local decoders with arbitrary displayed
-- high-degree paths.  The result is the specified single decoder,
-- after the exact EM pointwise cast and the unswapped loop collector.

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω^_; Ω^→; Ω^→∘∙)
import Hopf.StableRecognitionMappingCoefficients as Mapping
import Hopf.StableRecognitionLocalCoefficientStep as Selected
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionLongRelativeLES as Identity
import Hopf.StableRecognitionFiniteLoopConcatenation as Loops
import Hopf.StableRecognitionFiniteDecoderBlocks as Blocks
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Cast

module At (A : Type) (Coefficient : A → AbGroup ℓ-zero) where
  private
    module M = Local.At A Coefficient
    module S = Selected.At A Coefficient
    module C = Cast.At A Coefficient
    module B = Blocks.At (M.Cochains) (λ q → ≃∙map (M.step q))

  decode : (k q : ℕ) → (Ω^ k) (M.Cochains (Mapping.height k q)) →∙ M.Cochains q
  decode k q = ≃∙map (M.coordinates∙ k q)

  cast-selected : {d e : ℕ} (p : d ≡ e) → B.cast p ≡ C.cast p
  cast-selected {d} = J (λ e p → B.cast p ≡ C.cast p)
    (subst∙refl (M.Cochains) ∙ sym (C.cast-refl d))

  coordinates-cast : (k : ℕ) {q r : ℕ} (p : q ≡ r)
    → C.cast p ∘∙ decode k q
      ≡ decode k r ∘∙ Ω^→ k (C.cast (cong (Mapping.height k) p))
  coordinates-cast k {q} = J (λ r p → C.cast p ∘∙ decode k q
      ≡ decode k r ∘∙ Ω^→ k (C.cast (cong (Mapping.height k) p)))
    (cong (_∘∙ decode k q) (C.cast-refl q) ∙ ∘∙-idʳ (decode k q)
      ∙ sym (cong (decode k q ∘∙_)
        (cong (Ω^→ k) (C.cast-refl (Mapping.height k q))
          ∙ Identity.loops-identity k (M.Cochains (Mapping.height k q)))
        ∙ ∘∙-idˡ (decode k q)))

  opaque
    selected : (k l q : ℕ)
      → decode l q ∘∙ Ω^→ l (decode k (Mapping.height l q))
        ≡ (decode (l + k) q ∘∙ Ω^→ (l + k) (C.cast (Loops.degree k l q)))
          ∘∙ Loops.collect k l (M.Cochains (Mapping.height k (Mapping.height l q)))
    selected k l q = cong₂ _∘∙_ (sym (S.decoder-selected l q))
        (cong (Ω^→ l) (sym (S.decoder-selected k (Mapping.height l q))))
      ∙ B.coordinates k l q
      ∙ cong (_∘∙ Loops.collect k l (M.Cochains (Mapping.height k (Mapping.height l q))))
          (cong₂ _∘∙_ (S.decoder-selected (l + k) q)
            (cong (Ω^→ (l + k)) (cast-selected (Loops.degree k l q))))

  module Degrees (k l q H U : ℕ)
    (first : H ≡ Mapping.height k U) (second : U ≡ Mapping.height l q) where
    private
      η = first ∙ cong (Mapping.height k) second
      δ = Loops.degree k l q
      total = l + k
      middle = Mapping.height k (Mapping.height l q)
      Ωfirst = Ω^→ k (C.cast first)
      Ωη = Ω^→ k (C.cast η)
      nested = Ω^→ l Ωη
      totalη = Ω^→ total (C.cast η)
      totalδ = Ω^→ total (C.cast δ)
      collector = Loops.collect k l (M.Cochains H)
      middle-collector = Loops.collect k l (M.Cochains middle)

    degree : H ≡ Mapping.height total q
    degree = η ∙ δ

    first-block : (Ω^ k) (M.Cochains H) →∙ M.Cochains U
    first-block = decode k U ∘∙ Ωfirst

    block : (Ω^ l) ((Ω^ k) (M.Cochains H)) →∙ M.Cochains q
    block = decode l q ∘∙ Ω^→ l (C.cast second ∘∙ first-block)

    private
      first-selected : C.cast second ∘∙ first-block
        ≡ decode k (Mapping.height l q) ∘∙ Ωη
      first-selected = sym (∘∙-assoc (C.cast second) (decode k U) Ωfirst)
        ∙ cong (_∘∙ Ωfirst) (coordinates-cast k second)
        ∙ ∘∙-assoc (decode k (Mapping.height l q))
            (Ω^→ k (C.cast (cong (Mapping.height k) second))) Ωfirst
        ∙ cong (decode k (Mapping.height l q) ∘∙_)
            (C.loops-cast-compose k first (cong (Mapping.height k) second))

    opaque
      coordinates : block ≡
        (decode total q ∘∙ Ω^→ total (C.cast degree)) ∘∙ collector
      coordinates = cong (λ f → decode l q ∘∙ Ω^→ l f) first-selected
        ∙ cong (decode l q ∘∙_) (Ω^→∘∙ l (decode k (Mapping.height l q)) Ωη)
        ∙ sym (∘∙-assoc (decode l q) (Ω^→ l (decode k (Mapping.height l q))) nested)
        ∙ cong (_∘∙ nested) (selected k l q)
        ∙ ∘∙-assoc (decode total q ∘∙ totalδ) middle-collector nested
        ∙ cong ((decode total q ∘∙ totalδ) ∘∙_)
            (Blocks.collect-natural k l (C.cast η))
        ∙ sym (∘∙-assoc (decode total q ∘∙ totalδ) totalη collector)
        ∙ cong (_∘∙ collector)
            (∘∙-assoc (decode total q) totalδ totalη
             ∙ cong (decode total q ∘∙_) (C.loops-cast-compose total η δ))
