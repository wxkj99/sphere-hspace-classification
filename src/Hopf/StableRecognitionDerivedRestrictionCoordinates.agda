{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedRestrictionCoordinates where

-- A restriction formula for the ORIGINAL long bilinear pairing is
-- transported to the literal root-E coordinates of the Z_s cover.
-- No representative is selected and no canonical product replaces it.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
open import Hopf.StableRecognitionMappingCoefficients using (height)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionWhiteheadLongRestriction as Long
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Geometry
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedCycleProducts as Cycles
import Hopf.StableRecognitionDerivedPairingIndices as Indices
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)

module Sections (B : Type) (F : B → Type) (M N s : ℕ) where

  -- Instantiate a generic record after its own positivity/elaboration
  -- check; a new record over the fully expanded actual LES modules
  -- causes the checker to traverse their entire geometric structure.
  long-at short-at : (L a n : ℕ) → LeftModule Integral.ℤRing ℓ-zero
  long-at L a n = LongDiagram.L (Long.Sections.diagram B F L a s n)
  short-at L a n = LongDiagram.E (Long.Sections.diagram B F L a s n)

  restrict-at : (L a n : ℕ) → LeftModuleHom (long-at L a n) (short-at L a n)
  restrict-at L a n = LongDiagram.restrict (Long.Sections.diagram B F L a s n)

  Data : (a b n m : ℕ) → Type
  Data a b n m = ProductData {R = Integral.ℤRing}
    {A = long-at M a n} {B = long-at N b m}
    {C = long-at (M + N) (a + b) (suc (height (suc (suc n)) m))}
    {U = short-at M a n} {V = short-at N b m}
    {W = short-at (M + N) (a + b) (suc (height (suc (suc n)) m))}
    (restrict-at M a n) (restrict-at N b m)
    (restrict-at (M + N) (a + b) (suc (height (suc (suc n)) m)))
    (Geometry.Actual.bilinear B F M N a b s n m)

  module At (a b k l : ℕ)
    (input : Data (source-stage s a) (source-stage s b) (homotopy-index s k) (homotopy-index s l)) where
    private
      c = a + b + triangle s
      m = k + l + s + 3
      module WM = Bridge.Sections B F M
      module VM = Bridge.Sections B F N
      module TM = Bridge.Sections B F (M + N)
      module W = WM.At s a k
      module V = VM.At s b l
      module T = TM.At s c m
      module R = Raw.Sections.Product B F M N s a b k l
      module C = Cycles.At B F M N s a b k l
      module Original = Geometry.Actual B F M N (source-stage s a) (source-stage s b)
        s (homotopy-index s k) (homotopy-index s l)

      Index : Type
      Index = ℕ × ℕ

      long-module short-module : Index → LeftModule Integral.ℤRing ℓ-zero
      long-module (a , n) = LongDiagram.L (Long.Sections.diagram B F (M + N) a s n)
      short-module (a , n) = LongDiagram.E (Long.Sections.diagram B F (M + N) a s n)

      restrict-map : (j : Index) → LeftModuleHom (long-module j) (short-module j)
      restrict-map (a , n) = LongDiagram.restrict (Long.Sections.diagram B F (M + N) a s n)

      module Natural = Reindex long-module short-module restrict-map

      index-path : Path Index
        (source-stage s a + source-stage s b , Original.degree)
        (source-stage s c , homotopy-index s m)
      index-path i = Indices.product-stage s a b i , Indices.product-degree s k l i

      short-target : LinearIso
        (short-module (source-stage s a + source-stage s b , Original.degree)) T.Diagram.E
      short-target = path-iso (cong short-module index-path)

      output : LeftModuleHom
        (short-module (source-stage s a + source-stage s b , Original.degree))
        (TM.Root.Raw.Middle s c m)
      output = compLeftModuleHom (LinearIso.forward short-target) (LinearIso.backward T.middle-coordinate)

    initial : C.InitialProduct
    initial .Bilinear.value x y = fst output (Bilinear.value (ProductData.short-product input)
      (fst (LinearIso.forward W.middle-coordinate) x) (fst (LinearIso.forward V.middle-coordinate) y))
    initial .Bilinear.left y = snd (compLeftModuleHom (LinearIso.forward W.middle-coordinate)
      (compLeftModuleHom (Bilinear.left-map (ProductData.short-product input)
        (fst (LinearIso.forward V.middle-coordinate) y)) output))
    initial .Bilinear.right x = snd (compLeftModuleHom (LinearIso.forward V.middle-coordinate)
      (compLeftModuleHom (Bilinear.right-map (ProductData.short-product input)
        (fst (LinearIso.forward W.middle-coordinate) x)) output))

    restriction : C.Restriction initial
    restriction x y = sym (LinearIso.retract T.middle-coordinate
        (fst (fst T.representative (Bilinear.value R.product x y))))
      ∙ cong (fst (LinearIso.backward T.middle-coordinate))
        (T.original-class (Bilinear.value R.product x y)
          ∙ Natural.forward-natural index-path (Bilinear.value Original.bilinear x y)
          ∙ cong (fst (LinearIso.forward short-target)) (ProductData.restrict-product input x y)
          ∙ cong (fst (LinearIso.forward short-target))
            (cong₂ (Bilinear.value (ProductData.short-product input))
              (sym (W.original-class x)) (sym (V.original-class y))))

    private
      module Result = C.FromInitial initial restriction

    product : Bilinear W.Page.Z.module-of V.Page.Z.module-of T.Page.Z.module-of
    product = Result.product

    on-representatives : ∀ x y → Bilinear.value product
      (fst W.representative x) (fst V.representative y)
      ≡ fst T.representative (Bilinear.value R.product x y)
    on-representatives = Result.on-representatives

    underlying-product : ∀ x y → fst (Bilinear.value product x y)
      ≡ Bilinear.value initial (fst x) (fst y)
    underlying-product = Result.underlying-product
