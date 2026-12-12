{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPageWindowPairing where

-- A previously constructed family of page products supplies the SAME
-- seven products of the native window. Actual integral geometry then
-- proves their laws; no current kernel or current H-product is assumed.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Bool using (false)
open import Bott.Algebra.ModuleHomologyWindow
open import Hopf.StableRecognitionSignedWindowPairing using (SignedPairing)
open import Hopf.StableRecognitionSignedWindowTransfer using (Surjective)
import Hopf.StableRecognitionDerivedPageProductFamily as Family
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedLongRelativeDifferential as Relative
import Hopf.StableRecognitionDerivedTowerPages as Pages
import Hopf.StableRecognitionDerivedTowerExponentTwo as Two
import Hopf.StableRecognitionDerivedGeometricProducts as Raw
import Hopf.StableRecognitionDerivedActualRawBoundaryLaws as Laws
import Hopf.StableRecognitionDerivedNativeRange as Range
import Hopf.StableRecognitionCharacteristicTwoWindowTransfer as Products
import Hopf.StableRecognitionWindowProductRepresentatives as Representatives
import Hopf.StableRecognitionSignedWindowFromRepresentatives as Transfer

module At (B : Type) (F : B → Type) (M N s : ℕ)
  (previous : Family.Sections.Family B F M N s)
  (a b k l : ℕ) (left-large : 3 ≤ a) (right-large : 3 ≤ b) where
  private
    module I = Indices.Window s a b k l
    module W = Relative.Sections.WindowAt B F M s a k
    module V = Relative.Sections.WindowAt B F N s b l
    module T = Relative.Sections.WindowAt B F (M + N) s I.c I.m
    module WM = Pages.Sections B F M
    module VM = Pages.Sections B F N
    module TM = Pages.Sections B F (M + N)
    module G = Raw.At B F M N s a b k l
    module R = Family.Sections B F M N s

    private
      a1 = Range.shift-preserves I.h a left-large
      b1 = Range.shift-preserves I.h b right-large
      a2 = Range.shift-preserves I.h (I.h + a) a1
      b2 = Range.shift-preserves I.h (I.h + b) b1

    module CC = R.Reindexed (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) I.cc-stage I.cc-degree
      (previous (I.h + a) (I.h + b) (suc k) (suc l) a1 b1)
    module UC = R.Reindexed a (I.h + b) (suc (suc k)) (suc l)
      I.c (suc (suc I.m)) I.uc-stage I.uc-degree
      (previous a (I.h + b) (suc (suc k)) (suc l) left-large b1)
    module CU = R.Reindexed (I.h + a) b (suc k) (suc (suc l))
      I.c (suc (suc I.m)) I.cu-stage I.cu-degree
      (previous (I.h + a) b (suc k) (suc (suc l)) a1 right-large)
    module LC = R.Reindexed (I.h + (I.h + a)) (I.h + b) k (suc l)
      (I.h + (I.h + I.c)) I.m I.lc-stage I.lc-degree
      (previous (I.h + (I.h + a)) (I.h + b) k (suc l) a2 b1)
    module CL = R.Reindexed (I.h + a) (I.h + (I.h + b)) (suc k) l
      (I.h + (I.h + I.c)) I.m I.cl-stage I.cl-degree
      (previous (I.h + a) (I.h + (I.h + b)) (suc k) l a1 b2)
    module UL = R.Reindexed a (I.h + (I.h + b)) (suc (suc k)) l
      (I.h + I.c) (suc I.m) I.ul-stage I.ul-degree
      (previous a (I.h + (I.h + b)) (suc (suc k)) l left-large b2)
    module LU = R.Reindexed (I.h + (I.h + a)) b k (suc (suc l))
      (I.h + I.c) (suc I.m) I.lu-stage I.lu-degree
      (previous (I.h + (I.h + a)) b k (suc (suc l)) a2 right-large)

  products : Products.Products (WM.window s a k) (VM.window s b l) (TM.window s I.c I.m)
  products .Products.Products.cc = CC.product
  products .Products.Products.uc = UC.product
  products .Products.Products.cu = CU.product
  products .Products.Products.lc = LC.product
  products .Products.Products.cl = CL.product
  products .Products.Products.ul = UL.product
  products .Products.Products.lu = LU.product

  representatives : Representatives.Representatives W.cover V.cover T.cover G.products products
  representatives .Representatives.Representatives.cc = CC.representatives
  representatives .Representatives.Representatives.uc = UC.representatives
  representatives .Representatives.Representatives.cu = CU.representatives
  representatives .Representatives.Representatives.lc = LC.representatives
  representatives .Representatives.Representatives.cl = CL.representatives
  representatives .Representatives.Representatives.ul = UL.representatives
  representatives .Representatives.Representatives.lu = LU.representatives

  private
    left-onto : Surjective W.cover
    left-onto .Surjective.upper = W.upper-onto
    left-onto .Surjective.center = W.center-onto
    left-onto .Surjective.lower = W.lower-onto
    right-onto : Surjective V.cover
    right-onto .Surjective.upper = V.upper-onto
    right-onto .Surjective.center = V.center-onto
    right-onto .Surjective.lower = V.lower-onto

    module Result = Transfer.At W.cover left-onto V.cover right-onto T.cover
      G.products (Laws.At.laws B F M N s a b k l left-large right-large)
      products representatives
      (Two.Sections.all-pages B F (M + N) s (I.h + I.c) (suc I.m))
      (Two.Sections.all-pages B F (M + N) s (I.h + (I.h + I.c)) I.m) false

  pairing : SignedPairing (WM.window s a k) (VM.window s b l) (TM.window s I.c I.m)
  pairing = Result.pairing

  kernels : G.KernelCompatibility
  kernels = Result.kernels
