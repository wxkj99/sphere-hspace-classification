{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedOriginalProductTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index; triangle)
import Hopf.StableRecognitionDerivedProductCoordinates as Modules
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Geometry
import Hopf.StableRecognitionDerivedLongRelativeProducts as Products
import Hopf.StableRecognitionBilinearIndexNaturality as BilinearPaths
import Hopf.StableRecognitionSetLinearCoordinates as Coordinates

-- The old integral products, before and after their two specified
-- native target transports.  This module only supplies coordinate
-- naturality; it does not define a replacement product.
module Family (B : Type) (F : B → Type) (M N s : ℕ) where
  private
    module X = Modules.Family B F M s
    module Y = Modules.Family B F N s
    module Z = Modules.Family B F (M + N) s

  Index : Type
  Index = Modules.Index × Modules.Index

  private
    module G (i : Index) = Geometry.Actual B F M N
      (fst (fst i)) (fst (snd i)) s (snd (fst i)) (snd (snd i))

  target : Index → Modules.Index
  target i = fst (fst i) + fst (snd i) , G.degree i

  product : (i : Index)
    → Bilinear (X.original (fst i)) (Y.original (snd i)) (Z.original (target i))
  product i = G.bilinear i

  module Natural = BilinearPaths.At
    (λ i → X.original (fst i)) (λ i → Y.original (snd i))
    (λ i → Z.original (target i)) product

module At (B : Type) (F : B → Type) (M N s a b k l c d : ℕ)
  (stage : a + b + triangle s ≡ c)
  (degree : k + l + s + 3 ≡ d) where
  private
    module X = Modules.Family B F M s
    module Y = Modules.Family B F N s
    module Z = Modules.Family B F (M + N) s
    module P = Family B F M N s
    module R = Products.Sections B F M N s
    module A = Modules.At B F M N s a b k l
    module Q = A.Reindexed c d stage degree
    module C = Coordinates.On (isSet× isSetℕ isSetℕ) Z.original
    module CX = Coordinates.On (isSet× isSetℕ isSetℕ) X.original
    module CY = Coordinates.On (isSet× isSetℕ isSetℕ) Y.original

  left-index right-index final-index : Modules.Index
  left-index = source-stage s a , homotopy-index s k
  right-index = source-stage s b , homotopy-index s l
  final-index = source-stage s c , homotopy-index s d

  selected-path : Path Modules.Index (P.target (left-index , right-index)) final-index
  selected-path = Q.combined-path

  raw-product : Bilinear (X.original left-index) (Y.original right-index) (Z.original final-index)
  raw-product = R.reindex a b k l c d stage degree

  private
    selected-value : (x : fst (X.original left-index)) (y : fst (Y.original right-index))
      → Bilinear.value raw-product x y
        ≡ C.forward selected-path (Bilinear.value (P.product (left-index , right-index)) x y)
    selected-value x y = C.composite A.product-path Q.reindex-path selected-path
      (Bilinear.value (P.product (left-index , right-index)) x y)

  module Into (i j : Modules.Index)
    (left : Path Modules.Index left-index i) (right : Path Modules.Index right-index j) where

    private
      input-path : Path P.Index (left-index , right-index) (i , j)
      input-path r = left r , right r

      product-path : Path Modules.Index (P.target (left-index , right-index)) (P.target (i , j))
      product-path = cong P.target input-path

    output : Path Modules.Index final-index (P.target (i , j))
    output = sym selected-path ∙ product-path

    opaque
      value : (q : Path Modules.Index final-index (P.target (i , j)))
        (x : fst (X.original left-index)) (y : fst (Y.original right-index))
        → C.forward q (Bilinear.value raw-product x y)
          ≡ Bilinear.value (P.product (i , j)) (CX.forward left x) (CY.forward right y)
      value q x y = cong (C.forward q) (selected-value x y)
        ∙ C.composite selected-path q product-path
            (Bilinear.value (P.product (left-index , right-index)) x y)
        ∙ P.Natural.forward-natural input-path x y
