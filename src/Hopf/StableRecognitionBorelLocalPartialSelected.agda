{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionBorelLocalPartialSelected where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat using (ℕ; suc)
open import Cubical.Algebra.AbGroup using (AbGroup)
open import Cubical.Homotopy.Loopspace using (Ω^→)
import Hopf.StableRecognitionLocalCohomology as Local
import Hopf.StableRecognitionBorelLocalPartialDecoder as Partial
import Hopf.StableRecognitionBorelLocalDecoderBlocks as Blocks
import Hopf.StableRecognitionBorelLocalCoefficientTransport as Cast
import Hopf.StableRecognitionBorelLoopFlatten as Flatten
import Hopf.StableRecognitionFiniteDecoderBlocks as Generic

module At (B : Type) (C : B → AbGroup ℓ-zero) where
  private
    module L = Local.At B C
    module P = Partial.At B C
    module D = Blocks.At B C
    module T = Cast.At B C
    module G = Generic.At L.Cochains (λ q → ≃∙map (L.step q))

  selected : (k m : ℕ)
    → ≃∙map (P.decode k m)
      ≡ ≃∙map (L.coordinates∙ k (suc (suc m)))
        ∘∙ Ω^→ k (T.cast (sym (Flatten.height-two k m)))
  selected k m = G.along-domain k 0 (suc (suc m)) (sym (Flatten.height-two k m))
      (≃∙map (P.decode k m)) (≃∙map (L.coordinates∙ k (suc (suc m))))
      (λ i → ≃∙map (P.original-path k m (~ i)))
    ∙ cong (≃∙map (L.coordinates∙ k (suc (suc m))) ∘∙_)
        (cong (Ω^→ k) (D.cast-selected (sym (Flatten.height-two k m))))
