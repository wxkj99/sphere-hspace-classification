{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionPolynomialColumns where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.List.Base using (List; []; _∷_; length)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
open import Cubical.Data.Unit using (tt)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.SetQuotients as Q
open import LW.CohBase using (H; pullH)
open import LW.AdemAlgebra using (pull-add)
open import Hopf.GeometricAdemExtension using (zeroH; plus)
open import Hopf.StableRecognitionIndices using (Adm; rawWord)
open import Hopf.StableRecognitionSums using (F₂)
open import Hopf.StableRecognitionDetection using (column; columns; raw-pull)
open import Hopf.MilnorAdmissibleTargets using (repeat)
open import Hopf.MilnorDyadicTrajectories using (parityCoefficient)
open import Hopf.StableRecognitionMonomialDetection using
  (Space; coordinate; monomial; probe; probe-zero; probe-add; scalar; module A; module U)
open import Hopf.StableRecognitionWordDetection using (on-target)
import Hopf.StableRecognitionTestSpace as Finite
import Hopf.StableRecognitionOperationTotal as Operation
import Hopf.MilnorTriangularLists as Lists

module O = Operation.On Space

-- Project onto a finite block of actual RP∞ factors. Naturality below
-- therefore reflects a detected nonzero class back to exactly the
-- finite testing space used by StableRecognitionDetection.
project : (m n : ℕ) → Space → Finite.Space m
project zero n x = tt
project (suc m) n x = x n , project m (suc n) x

product : ∀ m n → A.embed (pullH m (project m n) ST.∣ Finite.product m ∣₂)
  ≡ monomial n (repeat m 0)
product zero n = refl
product (suc zero) n = sym (A.mul-unit (A.embed (coordinate n) A.⊗ A.one)
  ∙ A.mul-unit (A.embed (coordinate n)))
product (suc (suc m)) n = cong₂ A._⊗_ (sym (A.mul-unit (A.embed (coordinate n))))
  (product (suc m) (suc n))

on-column : ∀ m r (x : Adm r)
  → A.embed (pullH (m + r) (project m 0) (column m r x))
    ≡ O.word (x .fst) (monomial 0 (repeat m 0))
on-column m r (w , admissible , degree) = sym (cong A.embed
    (raw-pull m _ (project m 0) ST.∣ Finite.product m ∣₂))
  ∙ O.raw-cast m degree (rawWord w) (pullH m (project m 0) ST.∣ Finite.product m ∣₂)
  ∙ O.on-word m w (pullH m (project m 0) ST.∣ Finite.product m ∣₂)
  ∙ cong (O.word w) (product m 0)

test : (m r : ℕ) → List ℕ → H (m + r) (Finite.Space m) → U.Total
test m r cs x = probe cs (A.embed (pullH (m + r) (project m 0) x))

test-zero : ∀ m r cs → test m r cs (zeroH (m + r)) ≡ U.z
test-zero m r cs = cong (probe cs) (A.embed-zero (m + r)) ∙ probe-zero cs

test-add : ∀ m r cs x y → test m r cs (plus (m + r) x y)
  ≡ test m r cs x U.⊞ test m r cs y
test-add m r cs x y = cong (probe cs)
    (cong A.embed (pull-add (m + r) (project m 0) x y) ∙ A.embed-add (m + r) _ _)
  ∙ probe-add cs _ _

column-value : ∀ m r cs → length cs ≡ m → (x : Adm r)
  → test m r cs (column m r x) ≡ scalar (parityCoefficient (x .fst) cs)
column-value m r cs size x = cong (probe cs) (on-column m r x
    ∙ cong (O.word (x .fst)) (cong (monomial 0) (cong (λ m → repeat m 0) (sym size))))
  ∙ on-target (x .fst) cs

private
  scalar-add : ∀ b c → scalar (b ⊕ c) ≡ scalar b U.⊞ scalar c
  scalar-add false false = sym (U.add-unit U.z)
  scalar-add false true = sym (U.unit-add U.one)
  scalar-add true false = sym (U.add-unit U.one)
  scalar-add true true = sym (U.double U.one)

sum-value : ∀ m r cs → length cs ≡ m → (xs : List (Adm r))
  → test m r cs (columns m r Q.[ xs ])
    ≡ scalar (Lists.sum (λ x → parityCoefficient (x .fst) cs) xs)
sum-value m r cs size [] = test-zero m r cs
sum-value m r cs size (x ∷ xs) = test-add m r cs _ _
  ∙ cong₂ U._⊞_ (column-value m r cs size x) (sum-value m r cs size xs)
  ∙ sym (scalar-add _ _)

quotient-value : ∀ m r cs → length cs ≡ m → (v : F₂ (Adm r))
  → test m r cs (columns m r v)
    ≡ scalar (Lists.fold (λ x → parityCoefficient (x .fst) cs) v)
quotient-value m r cs size = Q.elimProp (λ _ → U.setTotal _ _) (sum-value m r cs size)
