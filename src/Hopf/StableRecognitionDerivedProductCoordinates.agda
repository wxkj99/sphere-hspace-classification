{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedProductCoordinates where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Cubical.Homotopy.Group.Base using (πHom)
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index; triangle)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionSmashIntegralPairing as Homotopy
import Hopf.StableRecognitionSmashRelativeIntegralPairing as Relative
import Hopf.StableRecognitionWhiteheadLongSectionPairing as Sections
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Geometry
import Hopf.StableRecognitionWhiteheadLongProductCoordinates as GeometryCoordinates
import Hopf.StableRecognitionDerivedLongRelativeProducts as Products
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionSetLinearCoordinates as Transport

Index : Type
Index = ℕ × ℕ

-- The coordinate map is a family over the actual stage and degree.
-- This allows reindexing a product without inventing a new target
-- equivalence or losing the point paths of the old one.
module Family (B : Type) (F : B → Type) (M s : ℕ) where
  private
    module R (a n : ℕ) = Restriction.Sections B F M a s n
    module S (a : ℕ) = Sections.Layer B F M a (suc s)

  original strict : Index → LeftModule Integral.ℤRing ℓ-zero
  original i = LongDiagram.L (R.diagram (fst i) (snd i))
  strict i = Homotopy.π-module (S.layer (fst i)) (snd i)

  map : (i : Index) → LeftModuleHom (original i) (strict i)
  map i = Integral.linear (πHom (suc (snd i))
    (≃∙map (R.long-fiber-equivalence (fst i) (snd i))))

  module Natural = Reindex original strict map
  module Coordinate = Transport.On (isSet× isSetℕ isSetℕ) strict

module At (B : Type) (F : B → Type) (M N s a b k l : ℕ) where
  private
    A = source-stage s a
    B′ = source-stage s b
    n = homotopy-index s k
    m = homotopy-index s l
    module G = Geometry.Actual B F M N A B′ s n m
    module C = GeometryCoordinates.At B F M N A B′ s n m
    module S = Sections.At B F M N A B′ (suc s)
    module Q = Relative.At S.left-layer S.right-layer S.target-layer S.pairing n m
    module R = Products.Sections B F M N s
    module P = R.Product a b k l
    module X = Family B F M s
    module Y = Family B F N s
    module Z = Family B F (M + N) s

  left-index right-index original-index page-index : Index
  left-index = A , n
  right-index = B′ , m
  original-index = A + B′ , G.degree
  page-index = source-stage s (a + b + triangle s) , homotopy-index s (k + l + s + 3)

  product-path : Path Index original-index page-index
  product-path i = Indices.product-stage s a b i , Indices.product-degree s k l i

  left-forward : fst (X.original left-index) → fst (X.strict left-index)
  left-forward = fst (X.map left-index)

  right-forward : fst (Y.original right-index) → fst (Y.strict right-index)
  right-forward = fst (Y.map right-index)

  strict-product : Bilinear (X.strict left-index) (Y.strict right-index) (Z.strict original-index)
  strict-product = Q.bilinear

  target-forward : fst (Z.original page-index) → fst (Z.strict page-index)
  target-forward = fst (Z.map page-index)

  product-coordinate : LinearIso (Z.strict original-index) (Z.strict page-index)
  product-coordinate = path-iso (cong Z.strict product-path)

  opaque
    product : (x : fst (X.original left-index)) (y : fst (Y.original right-index))
      → target-forward (Bilinear.value P.product x y)
        ≡ fst (LinearIso.forward product-coordinate)
          (Bilinear.value strict-product (left-forward x) (right-forward y))
    product x y = Z.Natural.forward-natural product-path (Bilinear.value G.bilinear x y)
      ∙ cong (Z.Coordinate.forward product-path) (C.product x y)

  -- Every one of the seven native-window products is this existing
  -- reindex operation with its named stage/degree equations.  The
  -- theorem keeps both specified transports, then composes their
  -- paths in Nat × Nat; it does not identify module paths by UIP.
  module Reindexed (c d : ℕ)
    (stage : a + b + triangle s ≡ c) (degree : k + l + s + 3 ≡ d) where

    final-index : Index
    final-index = source-stage s c , homotopy-index s d

    reindex-path : Path Index page-index final-index
    reindex-path i = source-stage s (stage i) , homotopy-index s (degree i)

    combined-path : Path Index original-index final-index
    combined-path = product-path ∙ reindex-path

    target-coordinate : LinearIso (Z.strict original-index) (Z.strict final-index)
    target-coordinate = path-iso (cong Z.strict combined-path)

    forward : fst (Z.original final-index) → fst (Z.strict final-index)
    forward = fst (Z.map final-index)

    opaque
      value : (x : fst (X.original left-index)) (y : fst (Y.original right-index))
        → forward (Bilinear.value (R.reindex a b k l c d stage degree) x y)
          ≡ fst (LinearIso.forward target-coordinate)
            (Bilinear.value strict-product (left-forward x) (right-forward y))
      value x y = Z.Natural.forward-natural reindex-path (Bilinear.value P.product x y)
        ∙ cong (Z.Coordinate.forward reindex-path) (product x y)
        ∙ Z.Coordinate.composite product-path reindex-path combined-path
          (Bilinear.value strict-product (left-forward x) (right-forward y))

      coherent : (path : Path Index original-index final-index)
        (x : fst (Z.strict original-index))
        → fst (LinearIso.forward target-coordinate) x ≡ Z.Coordinate.forward path x
      coherent path x = Z.Coordinate.coherent combined-path path x
