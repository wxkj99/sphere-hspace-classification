{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionWordDetection where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Bool using (Bool; false; true; _and_)
open import Cubical.Data.Unit using (Unit)
open import Hopf.MilnorForwardCoefficients using (target; costA; sumAdvance; runWord; listEqual; forward-coefficient)
open import Hopf.MilnorDyadicTrajectories using (equal; parityCoefficient)
open import Hopf.MilnorAdmissibleTargets using (repeat)
open import Hopf.StableRecognitionMonomialDetection using (Space; monomial; probe; probe-zero; probe-add; pairing; scalar; module A; module U)
import Hopf.StableRecognitionFiniteSums as Finite
import Hopf.StableRecognitionOperationTotal as Operation
import Hopf.StableRecognitionDyadicCartan as Cartan

module AS = Finite.Sum Space
module US = Finite.Sum Unit
module O = Operation.On Space

private
  normalized : ∀ b → scalar b ≡ US.select b U.one
  normalized false = refl
  normalized true = refl

-- Arbitrary linear terminal tests can be pushed backwards through the
-- forward finite Cartan tree. This handles a word in the correct order
-- (the rightmost square acts first).
module Test (L : A.Total → U.Total) (zero : L A.z ≡ U.z)
  (linear : ∀ x y → L (x A.⊞ y) ≡ L x U.⊞ L y) where
  private
    selected : ∀ b x → L (AS.select b x) ≡ US.select b (L x)
    selected false x = zero
    selected true x = refl

  square : (a : ℕ) (cs : List ℕ) (k : List ℕ → Bool)
    → (∀ ds → L (monomial 0 ds) ≡ US.select (k ds) U.one)
    → L (O.apply a (monomial 0 cs))
      ≡ US.select (sumAdvance cs (λ s → equal a (costA s) and k (target s))) U.one
  square a cs k value = cong L (Cartan.At.square 0 cs a)
    ∙ Finite.Map.through Space Unit L linear cs _
    ∙ US.congruent cs _ _ (λ s → selected (equal a (costA s)) (monomial 0 (target s))
      ∙ cong (US.select (equal a (costA s))) (value (target s))
      ∙ US.select-and (equal a (costA s)) (k (target s)) U.one)
    ∙ US.scalar-sum cs _ U.one

evaluate : (w cs : List ℕ) (L : A.Total → U.Total) (zero : L A.z ≡ U.z)
  (linear : ∀ x y → L (x A.⊞ y) ≡ L x U.⊞ L y) (k : List ℕ → Bool)
  → (∀ ds → L (monomial 0 ds) ≡ US.select (k ds) U.one)
  → L (O.word w (monomial 0 cs)) ≡ US.select (runWord w cs k) U.one
evaluate [] cs L zero linear k value = value cs
evaluate (a ∷ w) cs L zero linear k value = evaluate w cs (λ x → L (O.apply a x))
  zero (λ x y → linear (O.apply a x) (O.apply a y))
  (λ ds → sumAdvance ds (λ s → equal a (costA s) and k (target s)))
  (λ ds → Test.square L zero linear a ds k value)

word-pairing : ∀ w cs ds → probe ds (O.word w (monomial 0 cs))
  ≡ scalar (runWord w cs (λ es → listEqual es ds))
word-pairing w cs ds = evaluate w cs (probe ds) (probe-zero ds) (probe-add ds)
  (λ es → listEqual es ds) (λ es → pairing ds es ∙ normalized (listEqual es ds))
  ∙ sym (normalized (runWord w cs (λ es → listEqual es ds)))

on-target : ∀ w ds → probe ds (O.word w (monomial 0 (repeat (length ds) 0)))
  ≡ scalar (parityCoefficient w ds)
on-target w ds = word-pairing w (repeat (length ds) 0) ds
  ∙ cong scalar (forward-coefficient w ds)
