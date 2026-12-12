{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedLongRelativeProducts where

-- Seven actual raw products for the native differential windows.  The
-- products come from the chosen Whitehead relative smash pairing and
-- its actual integral homotopy pairing.  This file supplies no signed
-- boundary identities or compatibility with the page kernels.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Algebra.Module
open import Bott.Algebra.ModuleHomologyWindow using (Window)
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
open import Hopf.StableRecognitionDerivedIndices
open import Hopf.StableRecognitionLongRelativeCycles using (LongDiagram)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionWhiteheadLongRestriction as Restriction
import Hopf.StableRecognitionWhiteheadLongIntegralPairing as Geometry
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedLongRelativeDifferential as Differential

module Sections (B : Type) (F : B → Type) (M N s : ℕ) where
  long-module : (L a n : ℕ) → LeftModule Integral.ℤRing ℓ-zero
  long-module L a n = LongDiagram.L (Restriction.Sections.diagram B F L a s n)

  raw-module : (L a k : ℕ) → LeftModule Integral.ℤRing ℓ-zero
  raw-module L a k = long-module L (source-stage s a) (homotopy-index s k)

  module Product (a b k l : ℕ) where
    private
      module Actual = Geometry.Actual B F M N (source-stage s a) (source-stage s b)
        s (homotopy-index s k) (homotopy-index s l)

    target-coordinate : LinearIso
      (long-module (M + N) (source-stage s a + source-stage s b) Actual.degree)
      (raw-module (M + N) (a + b + triangle s) (k + l + s + 3))
    target-coordinate = path-iso (cong₂ (long-module (M + N))
      (Indices.product-stage s a b) (Indices.product-degree s k l))

    product : Bilinear (raw-module M a k) (raw-module N b l)
      (raw-module (M + N) (a + b + triangle s) (k + l + s + 3))
    product = postcompose Actual.bilinear (LinearIso.forward target-coordinate)

  reindex : (a b k l c d : ℕ)
    → a + b + triangle s ≡ c → k + l + s + 3 ≡ d
    → Bilinear (raw-module M a k) (raw-module N b l) (raw-module (M + N) c d)
  reindex a b k l c d stage degree = postcompose (Product.product a b k l)
    (LinearIso.forward (path-iso (cong₂ (raw-module (M + N)) stage degree)))

  module Native (a b k l : ℕ) where
    private
      module I = Indices.Window s a b k l
      module W = Differential.Sections.WindowAt B F M s a k
      module V = Differential.Sections.WindowAt B F N s b l
      module T = Differential.Sections.WindowAt B F (M + N) s I.c I.m
      module W′ = Window W.raw
      module V′ = Window V.raw
      module T′ = Window T.raw

    cc : Bilinear W′.center V′.center T′.center
    cc = reindex (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) I.cc-stage I.cc-degree

    uc : Bilinear W′.upper V′.center T′.upper
    uc = reindex a (I.h + b) (suc (suc k)) (suc l)
      I.c (suc (suc I.m)) I.uc-stage I.uc-degree

    cu : Bilinear W′.center V′.upper T′.upper
    cu = reindex (I.h + a) b (suc k) (suc (suc l))
      I.c (suc (suc I.m)) I.cu-stage I.cu-degree

    lc : Bilinear W′.lower V′.center T′.lower
    lc = reindex (I.h + (I.h + a)) (I.h + b) k (suc l)
      (I.h + (I.h + I.c)) I.m I.lc-stage I.lc-degree

    cl : Bilinear W′.center V′.lower T′.lower
    cl = reindex (I.h + a) (I.h + (I.h + b)) (suc k) l
      (I.h + (I.h + I.c)) I.m I.cl-stage I.cl-degree

    ul : Bilinear W′.upper V′.lower T′.center
    ul = reindex a (I.h + (I.h + b)) (suc (suc k)) l
      (I.h + I.c) (suc I.m) I.ul-stage I.ul-degree

    lu : Bilinear W′.lower V′.upper T′.center
    lu = reindex (I.h + (I.h + a)) b k (suc (suc l))
      (I.h + I.c) (suc I.m) I.lu-stage I.lu-degree
