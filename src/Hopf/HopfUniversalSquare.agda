{-# OPTIONS --safe --lossy-unification #-}
module Hopf.HopfUniversalSquare where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; +-comm)
open Cubical.Data.Nat.PlusBis using (+'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_; map)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.HITs.SetTruncation as ST
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Homotopy.EilenbergMacLane.Base using (EM; EM∙)
open import LW.CohBase using (H; cupH; pullH; SqH; SqH-top)
open import LW.AdemAlgebra using (degree-loop)
open import Hopf.GeometricAdemExtension using (zeroH)
open import Hopf.GeometricAdemExpansion using (square; square-in; outside)
open import Hopf.LoopingAction using (τ; τ-square)
open import Hopf.Dimensions using (pow2)
import Hopf.StableRecognitionMonomialDetection as Detector

private
  open Detector using (Space; monomial; coordinate; probe; probe-zero; pairing; one-nonzero)
  module A = Detector.A
  module U = Detector.U

  square-monomial : (n : ℕ) (cs : List ℕ)
    → monomial n cs A.⊗ monomial n cs ≡ monomial n (map suc cs)
  square-monomial n [] = A.mul-unit A.one
  square-monomial n (c ∷ cs) = A.mul-shuffle
      (A.power (pow2 c) (A.embed (coordinate n))) (monomial (suc n) cs)
      (A.power (pow2 c) (A.embed (coordinate n))) (monomial (suc n) cs)
    ∙ cong₂ A._⊗_ (A.power-add (pow2 c) (pow2 c) (A.embed (coordinate n)))
      (square-monomial (suc n) cs)

  test : H 3 Space
  test = Detector.class 0 (0 ∷ 0 ∷ 0 ∷ [])

  test-square : A.embed (cupH 3 3 test test) ≡ monomial 0 (1 ∷ 1 ∷ 1 ∷ [])
  test-square = cong₂ A._⊗_ (Detector.normal 0 (0 ∷ 0 ∷ 0 ∷ []))
    (Detector.normal 0 (0 ∷ 0 ∷ 0 ∷ [])) ∙ square-monomial 0 (0 ∷ 0 ∷ 0 ∷ [])

  test-nonzero : ¬ (cupH 3 3 test test ≡ zeroH 6)
  test-nonzero killed = one-nonzero
    (sym (pairing (1 ∷ 1 ∷ 1 ∷ []) (1 ∷ 1 ∷ 1 ∷ []))
      ∙ cong (probe (1 ∷ 1 ∷ 1 ∷ []))
        (sym test-square ∙ cong A.embed killed ∙ A.embed-zero 6)
      ∙ probe-zero (1 ∷ 1 ∷ 1 ∷ []))

K₃ = EM∙ ℤ/2 3
ι : H 3 (EM ℤ/2 3)
ι = ST.∣ (λ x → x) ∣₂
square-class : H 6 (EM ℤ/2 3)
square-class = cupH 3 3 ι ι

opaque
  nonzero : ¬ (square-class ≡ zeroH 6)
  nonzero killed = test-nonzero (all-squares test)
    where
    all-squares : (u : H 3 Space) → cupH 3 3 u u ≡ zeroH 6
    all-squares = ST.elim (λ _ → ST.isSetPathImplicit)
      (λ f → cong (pullH 6 f) killed)

  square-top : square 3 3 ι ≡ square-class
  square-top = square-in 3 3 ≤-refl ι
    ∙ degree-loop (λ d → H d (EM ℤ/2 3)) 6 (+'≡+ 3 3 ∙ +-comm 3 3) (SqH 3 3 ≤-refl ι)
    ∙ SqH-top 3 ι

  suspension-zero : τ K₃ 5 square-class ≡ zeroH 5
  suspension-zero = cong (τ K₃ 5) (sym square-top)
    ∙ τ-square K₃ 2 3 ι ∙ outside 2 3 <-irrefl (τ K₃ 2 ι)

  suspension-zero-at : (b : EM ℤ/2 3) → τ (EM ℤ/2 3 , b) 5 square-class ≡ zeroH 5
  suspension-zero-at b = cong (τ (EM ℤ/2 3 , b) 5) (sym square-top)
    ∙ τ-square (EM ℤ/2 3 , b) 2 3 ι ∙ outside 2 3 <-irrefl (τ (EM ℤ/2 3 , b) 2 ι)
