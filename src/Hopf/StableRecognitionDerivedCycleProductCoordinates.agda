{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedCycleProductCoordinates where

-- Reindex the actual Z-product and its actual original restriction
-- along the same target Nat pair as the long product.  Every map is
-- the existing chosen representative, inclusion or root-page map.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; suc; _+_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionDerivedIndices using (source-stage; triangle)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
import Hopf.StableRecognitionIntegralModules as Integral
import Hopf.StableRecognitionDerivedActualOriginalRestriction as Original
import Hopf.StableRecognitionDerivedRestrictionOpaque as Opaque
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeProducts as Raw
import Hopf.StableRecognitionCycleProductTargetTransport as Transport

module At (B : Type) (F : B → Type) (M N s a b k l c d w v : ℕ)
  (left-stage : suc w ≡ source-stage s a)
  (right-stage : suc v ≡ source-stage s b)
  (stage : a + b + triangle s ≡ c) (degree : k + l + s + 3 ≡ d) where
  private
    c₀ = a + b + triangle s
    d₀ = k + l + s + 3
    module R = Opaque.At B F M N s a b k l w v left-stage right-stage
    module WM = Bridge.Sections B F M
    module VM = Bridge.Sections B F N
    module TM = Bridge.Sections B F (M + N)
    module G = Raw.Sections B F M N s

    long cycle root : ℕ × ℕ → LeftModule Integral.ℤRing ℓ-zero
    long p = G.raw-module (M + N) (fst p) (snd p)
    cycle p = TM.At.Page.Z.module-of s (fst p) (snd p)
    root p = TM.Root.Raw.Middle s (fst p) (snd p)

    index-path : Path (ℕ × ℕ) (c₀ , d₀) (c , d)
    index-path i = stage i , degree i

    module Result = Transport.At {R = Integral.ℤRing}
      {I = ℕ × ℕ}
      {A = WM.At.Diagram.L s a k} {B = VM.At.Diagram.L s b l}
      {ZA = WM.At.Page.Z.module-of s a k} {ZB = VM.At.Page.Z.module-of s b l}
      {OA = WM.Root.Raw.Middle s a k} {OB = VM.Root.Raw.Middle s b l}
      long cycle root
      (λ p → TM.At.representative s (fst p) (snd p))
      (λ p → TM.At.Page.Z.inclusion s (fst p) (snd p))
      (WM.At.representative s a k) (VM.At.representative s b l)
      (WM.At.Page.Z.inclusion s a k) (VM.At.Page.Z.inclusion s b l)
      {c = c₀ , d₀} {d = c , d} index-path
      (G.Product.product a b k l) R.initial R.product R.on-representatives R.underlying-product

  open Result using (cycle-coordinate; root-coordinate; initial; product;
    on-representatives; underlying-product; restriction) public

  abstract
    initial-value : (x : fst (WM.Root.Raw.Middle s a k)) (y : fst (VM.Root.Raw.Middle s b l))
      → Bilinear.value initial x y
        ≡ fst (LinearIso.forward root-coordinate)
          (Bilinear.value (Original.At.initial B F M N s a b k l w v left-stage right-stage) x y)
    initial-value x y = cong (fst (LinearIso.forward root-coordinate)) (R.initial-value x y)
