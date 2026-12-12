{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPreviousProductRestriction where

-- Actual next representatives have the SAME current initial product.
-- This is proved independently of the inductive page product, so its
-- geometry is never unfolded while constructing the homology product.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionDerivedIndices using (source-stage)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw
import Hopf.StableRecognitionDerivedLongRelativePreviousRepresentative as Previous
import Hopf.StableRecognitionDerivedCycleProductCoordinates as Cycles
import Hopf.StableRecognitionDerivedInitialCrossLength as Initial

module At (B : Type) (F : B → Type) (M N s a b k l w v : ℕ)
  (left-stage : suc w ≡ source-stage (suc s) a)
  (right-stage : suc v ≡ source-stage (suc s) b) where
  private
    module I = Indices.Window s a b k l
    module WM = Bridge.Sections B F M
    module VM = Bridge.Sections B F N
    module TM = Bridge.Sections B F (M + N)

    raw-next = Raw.Sections.reindex B F M N (suc s) a b k l I.c I.m I.next-stage I.next-degree
    previous-a = Previous.At.representative B F M s a k
    previous-b = Previous.At.representative B F N s b l
    previous-c = Previous.At.representative B F (M + N) s I.c I.m

    current : Bilinear {R = Integral.ℤRing}
      (WM.Root.Raw.Middle (suc s) a k) (VM.Root.Raw.Middle (suc s) b l)
      (TM.Root.Raw.Middle (suc s) I.c I.m)
    current = Cycles.At.initial B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) w v left-stage right-stage I.cc-stage I.cc-degree

  abstract
    restriction : (x : fst (WM.At.Diagram.L (suc s) a k))
      (y : fst (VM.At.Diagram.L (suc s) b l))
      → fst (fst previous-c (Bilinear.value raw-next x y))
        ≡ Bilinear.value current (fst (fst previous-a x)) (fst (fst previous-b y))
    restriction x y = Previous.At.original-value B F (M + N) s I.c I.m (Bilinear.value raw-next x y)
      ∙ Cycles.At.restriction B F M N (suc s) a b k l I.c I.m w v left-stage right-stage
          I.next-stage I.next-degree x y
      ∙ Cycles.At.initial-value B F M N (suc s) a b k l I.c I.m w v left-stage right-stage
          I.next-stage I.next-degree (fst (fst (WM.At.representative (suc s) a k) x))
          (fst (fst (VM.At.representative (suc s) b l) y))
      ∙ sym (Initial.At.value B F M N s a b k l w v left-stage right-stage
          (fst (fst (WM.At.representative (suc s) a k) x))
          (fst (fst (VM.At.representative (suc s) b l) y)))
      ∙ sym (Cycles.At.initial-value B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
          (I.h + I.c) (suc I.m) w v left-stage right-stage I.cc-stage I.cc-degree
          (fst (fst (WM.At.representative (suc s) a k) x))
          (fst (fst (VM.At.representative (suc s) b l) y)))
      ∙ cong₂ (Bilinear.value current)
          (sym (Previous.At.original-value B F M s a k x))
          (sym (Previous.At.original-value B F N s b l y))
