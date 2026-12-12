{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedInitialCrossLength where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSet×)
open import Cubical.Data.Nat using (ℕ; suc; _+_; isSetℕ)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear using (Bilinear)
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionDerivedIndices using (source-stage; homotopy-index)
import Hopf.StableRecognitionDerivedPairingIndices as Indices
import Hopf.StableRecognitionDerivedActualOriginalRestriction as Original
import Hopf.StableRecognitionDerivedShortDataCoherence as Data
import Hopf.StableRecognitionDerivedInitialOutputCoordinates as Output
import Hopf.StableRecognitionDerivedRestrictionCoordinates as Restriction
import Hopf.StableRecognitionDerivedLongRelativePages as Pages
import Hopf.StableRecognitionSetLinearCoordinates as Coordinates

-- The exact two initial products consumed by the native next-page
-- window agree after their named cc / next target transports.  This
-- is a theorem about the existing actual products, not a definition
-- of a new length-independent replacement product.
module At (B : Type) (F : B → Type) (M N s a b k l w v : ℕ)
  (left-stage : suc w ≡ source-stage (suc s) a)
  (right-stage : suc v ≡ source-stage (suc s) b) where
  private
    module I = Indices.Window s a b k l
    module W = Pages.Sections B F M
    module V = Pages.Sections B F N
    module T = Pages.Sections B F (M + N)
    module R = Restriction.Sections B F M N s
    n = homotopy-index (suc s) k
    m = homotopy-index (suc s) l
    module D = Data.At.Into B F M N w v n m
      (source-stage (suc s) a) (source-stage (suc s) b) left-stage right-stage
    module C = Output.At B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      (I.h + I.c) (suc I.m) I.cc-stage I.cc-degree (D.actual-data s)
    module Nxt = Output.At B F M N (suc s) a b k l
      I.c I.m I.next-stage I.next-degree (D.actual-data (suc s))
    module Current = Original.At B F M N s (I.h + a) (I.h + b) (suc k) (suc l)
      w v left-stage right-stage
    module Next = Original.At B F M N (suc s) a b k l w v left-stage right-stage
    module X = W.At s (I.h + a) (suc k)
    module Y = V.At s (I.h + b) (suc l)
    module Z = T.At s (I.h + I.c) (suc I.m)
    module Short = Coordinates.On (isSet× isSetℕ isSetℕ)
      (λ i → R.short-at (M + N) (fst i) (snd i))

  current : Bilinear (W.Root.Raw.Middle (suc s) a k) (V.Root.Raw.Middle (suc s) b l)
    (T.Root.Raw.Middle (suc s) I.c I.m)
  current = postcompose Current.initial (LinearIso.forward C.output-coordinate)

  next : Bilinear (W.Root.Raw.Middle (suc s) a k) (V.Root.Raw.Middle (suc s) b l)
    (T.Root.Raw.Middle (suc s) I.c I.m)
  next = postcompose Next.initial (LinearIso.forward Nxt.output-coordinate)

  opaque
    value : (x : fst (W.Root.Raw.Middle (suc s) a k))
      (y : fst (V.Root.Raw.Middle (suc s) b l))
      → Bilinear.value current x y ≡ Bilinear.value next x y
    value x y = C.value C.output-path x y
      ∙ cong (λ product → fst (LinearIso.backward Z.middle-coordinate)
          (Short.forward C.output-path (Bilinear.value product
            (fst (LinearIso.forward X.middle-coordinate) x)
            (fst (LinearIso.forward Y.middle-coordinate) y))))
          (D.short-product s (suc s))
      ∙ sym (Nxt.value C.output-path x y)
