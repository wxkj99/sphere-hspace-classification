{-# OPTIONS --safe --lossy-unification #-}
module Hopf.StableRecognitionDyadicCartan where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-assoc; +-comm; inj-+m; inj-m+; discreteℕ)
open Cubical.Data.Nat.PlusBis using (_+'_; +'≡+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as Empty
open import LW.AdemHorner using (RP)
open import Hopf.Dimensions using (pow2)
open import Hopf.MilnorForwardCoefficients using (Advance; target; costA; keepA; riseA)
open import Hopf.MilnorForwardDegrees using (remain; remain-cost)
open import Hopf.MilnorDyadicDegrees using (powerSum)
open import Hopf.MilnorDyadicTrajectories using (equal; equal-hit; equal-miss)
open import Hopf.StableRecognitionMonomialDetection using (Space; coordinate; monomial; class; normal; module A)
import Hopf.StableRecognitionCohomologyTotal as Total
import Hopf.StableRecognitionDyadicPowers as Power
import Hopf.StableRecognitionPolynomialCoefficients as Coefficient
import Hopf.StableRecognitionFiniteSums as Finite
import Hopf.StableRecognitionOperationTotal as Operation
import Hopf.GeometricAdemExpansion as Square

module B = Total.On (RP × Space)
module P = Total.Pull {X = RP × Space} snd
module S = Total.TotalSquare Space
module C = Coefficient.At Space
module AS = Finite.Sum Space
module BS = Finite.Sum (RP × Space)
module O = Operation.On Space

term : ℕ → A.Total → B.Total
term = C.monomial

private
  product-term : ∀ e f x y → term e x B.⊗ term f y ≡ term (e + f) (x A.⊗ y)
  product-term e f x y = B.mul-shuffle (B.power e C.u) (P.map x) (B.power f C.u) (P.map y)
    ∙ cong₂ B._⊗_ (B.power-add e f C.u) (sym (P.product x y))

  generator : ∀ n c → S.map (A.power (pow2 c) (A.embed (coordinate n)))
    ≡ term (pow2 c) (A.power (pow2 c) (A.embed (coordinate n)))
      B.⊞ term 0 (A.power (pow2 (suc c)) (A.embed (coordinate n)))
  generator n c = Power.At.formula Space (coordinate n) c
    ∙ cong (term (pow2 c) (A.power (pow2 c) (A.embed (coordinate n))) B.⊞_)
      (sym (B.unit-mul (P.map (A.power (pow2 (suc c)) (A.embed (coordinate n))))))

-- Expand the genuine total square. A keep choice contributes the old
-- dyadic power and a residual RP power; a rise choice doubles the
-- chosen coordinate. The sum contains exactly the finite Advance tree.
total-square : ∀ n cs → S.map (monomial n cs)
  ≡ BS.sum cs (λ s → term (remain s) (monomial n (target s)))
total-square n [] = S.unit ∙ sym (B.unit-mul B.one)
total-square n (c ∷ cs) = S.product _ _
  ∙ cong₂ B._⊗_ (generator n c) (total-square (suc n) cs)
  ∙ B.add-mul _ _ _
  ∙ cong₂ B._⊞_
    (BS.left-product _ cs _ ∙ BS.congruent cs _ _
      (λ s → product-term (pow2 c) (remain s) (A.power (pow2 c) (A.embed (coordinate n)))
        (monomial (suc n) (target s))))
    (BS.left-product _ cs _ ∙ BS.congruent cs _ _
      (λ s → product-term 0 (remain s) (A.power (pow2 (suc c)) (A.embed (coordinate n)))
        (monomial (suc n) (target s))))

module At (n : ℕ) (cs : List ℕ) where
  m = powerSum cs
  result : ℕ → A.Total
  result r = AS.sum cs (λ s → AS.select (equal r (costA s)) (monomial n (target s)))

  private
    column : ∀ r (bound : r ≤ m) (s : Advance cs)
      → C.read (bound .fst) (term (remain s) (monomial n (target s)))
        ≡ AS.select (equal r (costA s)) (monomial n (target s))
    column r bound s = choose (discreteℕ r (costA s))
      where
      e = bound .fst
      v = monomial n (target s)
      choose : Dec (r ≡ costA s) → C.read e (term (remain s) v) ≡ AS.select (equal r (costA s)) v
      choose (yes same) = cong (λ e → C.read e (term (remain s) v))
          (sym (inj-+m {m = r} (cong (remain s +_) same ∙ remain-cost s ∙ sym (bound .snd))))
        ∙ C.monomial-hit (remain s) v
        ∙ sym (cong (λ b → AS.select b v) (cong (equal r) (sym same) ∙ equal-hit r))
      choose (no apart) = C.monomial-miss e (remain s)
          (λ p → apart (inj-m+ {m = e}
            (bound .snd ∙ sym (remain-cost s) ∙ cong (_+ costA s) (sym p)))) v
        ∙ sym (cong (λ b → AS.select b v) (equal-miss r (costA s) apart))

    inside : ∀ r (bound : r ≤ m) → O.apply r (monomial n cs) ≡ result r
    inside r bound = sym (cong (O.apply r) (normal n cs))
      ∙ sym (C.square m r bound (bound .fst) degree (class n cs))
      ∙ cong (C.read (bound .fst)) (cong S.map (normal n cs) ∙ total-square n cs)
      ∙ Finite.Map.through (RP × Space) Space (C.read (bound .fst)) (λ _ _ → refl) cs _
      ∙ AS.congruent cs _ _ (column r bound)
      where
      e = bound .fst
      degree : e + (m + r) ≡ m +' m
      degree = +-assoc e m r ∙ cong (_+ r) (+-comm e m) ∙ sym (+-assoc m e r)
        ∙ cong (m +_) (bound .snd) ∙ sym (+'≡+ m m)

    outside : ∀ r → (r ≤ m → Empty.⊥) → O.apply r (monomial n cs) ≡ result r
    outside r large = sym (cong (O.apply r) (normal n cs))
      ∙ cong A.embed (Square.outside m r large (class n cs)) ∙ A.embed-zero (m + r)
      ∙ sym (AS.congruent cs _ (λ _ → A.z) (λ s →
        cong (λ b → AS.select b (monomial n (target s)))
          (equal-miss r (costA s) (λ p → large
            (subst (_≤ m) (sym p) (remain s , remain-cost s))))
        ) ∙ AS.zero cs)

  square : ∀ r → O.apply r (monomial n cs) ≡ result r
  square r = choose (≤Dec r m)
    where
    choose : Dec (r ≤ m) → O.apply r (monomial n cs) ≡ result r
    choose (yes bound) = inside r bound
    choose (no large) = outside r large
