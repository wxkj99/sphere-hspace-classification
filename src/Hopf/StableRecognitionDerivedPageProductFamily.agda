{-# OPTIONS --safe --cubical --guardedness --lossy-unification #-}
module Hopf.StableRecognitionDerivedPageProductFamily where

-- The induction state remembers an actual E_s product together with
-- its formula on the specified original long representatives.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; _+_)
open import Cubical.Data.Nat.Order using (_≤_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Algebra.Module
open import Hopf.StableRecognitionBilinear
open import Hopf.StableRecognitionDerivedIndices using (triangle)
open import Hopf.StableRecognitionProductRestrictionData using (ProductData)
open import Hopf.StableRecognitionExactCoupleCoordinates
open import Hopf.StableRecognitionSurjectiveBilinearDescent using (postcompose)
import Hopf.StableRecognitionDerivedLongRelativePages as Bridge
import Hopf.StableRecognitionDerivedLongRelativeProducts as RawAPI
import Hopf.StableRecognitionIntegralModules as Integral

module Sections (B : Type) (F : B → Type) (M N s : ℕ) where
  private
    module WM = Bridge.Sections B F M
    module VM = Bridge.Sections B F N
    module TM = Bridge.Sections B F (M + N)
    module Raw = RawAPI.Sections B F M N s

  Data : (a b k l : ℕ) → Type
  Data a b k l = ProductData {ℓ = ℓ-zero} {R = Integral.ℤRing}
    {A = Raw.raw-module M a k} {B = Raw.raw-module N b l}
    {C = Raw.raw-module (M + N) (a + b + triangle s) (k + l + s + 3)}
    {U = WM.P.E s a k} {V = VM.P.E s b l}
    {W = TM.P.E s (a + b + triangle s) (k + l + s + 3)}
    (WM.At.to-page s a k) (VM.At.to-page s b l)
    (TM.At.to-page s (a + b + triangle s) (k + l + s + 3))
    (Raw.Product.product a b k l)

  Family : Type
  Family = (a b k l : ℕ) → 3 ≤ a → 3 ≤ b → Data a b k l

  module Reindexed (a b k l c d : ℕ)
    (stage : a + b + triangle s ≡ c) (degree : k + l + s + 3 ≡ d)
    (input : Data a b k l) where
    private
      module Natural = Reindex {R = Integral.ℤRing} {I = ℕ × ℕ}
        (λ (p : ℕ × ℕ) → Raw.raw-module (M + N) (fst p) (snd p))
        (λ (p : ℕ × ℕ) → TM.P.E s (fst p) (snd p))
        (λ (p : ℕ × ℕ) → TM.At.to-page s (fst p) (snd p))
      index-path : Path (ℕ × ℕ)
        (a + b + triangle s , k + l + s + 3) (c , d)
      index-path i = stage i , degree i

    target-coordinate : LinearIso {R = Integral.ℤRing}
      (TM.P.E s (a + b + triangle s) (k + l + s + 3)) (TM.P.E s c d)
    target-coordinate = path-iso (cong₂ (TM.P.E s) stage degree)

    product : Bilinear {R = Integral.ℤRing} (WM.P.E s a k) (VM.P.E s b l) (TM.P.E s c d)
    product = postcompose (ProductData.short-product input) (LinearIso.forward target-coordinate)

    representatives : ∀ x y
      → fst (TM.At.to-page s c d) (Bilinear.value (Raw.reindex a b k l c d stage degree) x y)
        ≡ Bilinear.value product (fst (WM.At.to-page s a k) x) (fst (VM.At.to-page s b l) y)
    representatives x y = Natural.forward-natural index-path (Bilinear.value (Raw.Product.product a b k l) x y)
      ∙ cong (fst (LinearIso.forward target-coordinate)) (ProductData.restrict-product input x y)
