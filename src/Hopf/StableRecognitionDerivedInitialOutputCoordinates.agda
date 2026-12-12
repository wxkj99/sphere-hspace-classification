{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedInitialOutputCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index; triangle)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedRestrictionCoordinates as Restriction
import Hopf.StableRecognitionDerivedLongRelativePages as Pages
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionSetLinearCoordinates as Coordinates

-- Normalize the output of the ORIGINAL root-Middle initial product,
-- including its native target reindex.  The recursive middle path is
-- retained; only the genuine Nat × Nat index set removes path choices.
module At (B : Type) (F : B → Type) (M N s a b k l c d : ℕ)
  (stage : a + b + triangle s ≡ c) (degree : k + l + s + 3 ≡ d)
  (input : Restriction.Sections.Data B F M N s
    (source-stage s a) (source-stage s b) (homotopy-index s k) (homotopy-index s l)) where
  private
    module R = Restriction.Sections B F M N s
    module Result = R.At a b k l input
    module W = Pages.Sections B F M
    module V = Pages.Sections B F N
    module T = Pages.Sections B F (M + N)
    module WX = W.At s a k
    module VY = V.At s b l
    c₀ = a + b + triangle s
    d₀ = k + l + s + 3
    product-degree = suc (height (suc (suc (homotopy-index s k))) (homotopy-index s l))

  Index : Type
  Index = ℕ × ℕ

  private
    root short : Index → LeftModule Integral.ℤRing ℓ-zero
    root i = T.Root.Raw.Middle s (fst i) (snd i)
    short i = R.short-at (M + N) (fst i) (snd i)

    original-index : Index → Index
    original-index i = source-stage s (fst i) , homotopy-index s (snd i)

    middle-coordinate : (i : Index) → LinearIso (root i) (short (original-index i))
    middle-coordinate i = T.At.middle-coordinate s (fst i) (snd i)

    module Natural = Reindex (λ i → short (original-index i)) root
      (λ i → LinearIso.backward (middle-coordinate i))
    module C = Coordinates.On (isSet× isSetℕ isSetℕ) short

  product-index final-index : Index
  product-index = source-stage s a + source-stage s b , product-degree
  final-index = source-stage s c , homotopy-index s d

  native-path : Path Index (c₀ , d₀) (c , d)
  native-path i = stage i , degree i

  private
    product-path : Path Index product-index (original-index (c₀ , d₀))
    product-path i = Indices.product-stage s a b i , Indices.product-degree s k l i

    after-path : Path Index (original-index (c₀ , d₀)) final-index
    after-path = cong original-index native-path

  output-path : Path Index product-index final-index
  output-path = product-path ∙ after-path

  output-coordinate : LinearIso (root (c₀ , d₀)) (root (c , d))
  output-coordinate = path-iso (cong root native-path)

  opaque
    value : (q : Path Index product-index final-index)
      (x : fst (W.Root.Raw.Middle s a k)) (y : fst (V.Root.Raw.Middle s b l))
      → fst (LinearIso.forward output-coordinate) (Bilinear.value Result.initial x y)
        ≡ fst (LinearIso.backward (middle-coordinate (c , d)))
          (C.forward q (Bilinear.value (ProductData.short-product input)
            (fst (LinearIso.forward WX.middle-coordinate) x)
            (fst (LinearIso.forward VY.middle-coordinate) y)))
    value q x y = sym (Natural.forward-natural native-path
        (C.forward product-path (Bilinear.value (ProductData.short-product input)
          (fst (LinearIso.forward WX.middle-coordinate) x)
          (fst (LinearIso.forward VY.middle-coordinate) y))))
      ∙ cong (fst (LinearIso.backward (middle-coordinate (c , d))))
        (C.composite product-path after-path q (Bilinear.value (ProductData.short-product input)
          (fst (LinearIso.forward WX.middle-coordinate) x)
          (fst (LinearIso.forward VY.middle-coordinate) y)))
