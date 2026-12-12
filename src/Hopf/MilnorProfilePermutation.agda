{-# OPTIONS --safe #-}
module Hopf.MilnorProfilePermutation where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map; length)
open import Cubical.Data.List.Properties using (++-assoc)
open import Cubical.Data.Bool using (Bool; _and_)
open import Hopf.MilnorDyadicTrajectories using
  (allZero; parityCoefficient; equal; source; cost; sumSteps-cong)
open import Hopf.MilnorDyadicSymmetry using
  (swapAt; swap-prefix; transition; transition-cong; transition-swap)
open import Hopf.MilnorDualCoordinates using (equal-on-admissibles)
import Hopf.MilnorActualDual as Dual
import Hopf.StableRecognitionActualCoefficients as Actual

private
  zero-swap : ∀ k cs → allZero (swapAt k cs) ≡ allZero cs
  zero-swap zero [] = refl
  zero-swap zero (a ∷ []) = refl
  zero-swap zero (zero ∷ zero ∷ cs) = refl
  zero-swap zero (zero ∷ suc b ∷ cs) = refl
  zero-swap zero (suc a ∷ zero ∷ cs) = refl
  zero-swap zero (suc a ∷ suc b ∷ cs) = refl
  zero-swap (suc k) [] = refl
  zero-swap (suc k) (zero ∷ cs) = zero-swap k cs
  zero-swap (suc k) (suc a ∷ cs) = refl

parity-swap : ∀ w k cs → parityCoefficient w (swapAt k cs) ≡ parityCoefficient w cs
parity-swap [] k cs = zero-swap k cs
parity-swap (a ∷ w) k cs = transition-swap k cs
  (λ n ds → equal a n and parityCoefficient w ds)
  ∙ transition-cong cs _ _ (λ n ds → cong (equal a n and_) (parity-swap w k ds))

parity-swap-under : ∀ w ps a b cs
  → parityCoefficient w (ps ++ a ∷ b ∷ cs) ≡ parityCoefficient w (ps ++ b ∷ a ∷ cs)
parity-swap-under w ps a b cs = sym (parity-swap w (length ps) (ps ++ a ∷ b ∷ cs))
  ∙ cong (parityCoefficient w) (swap-prefix ps a b cs)

parity-zero : ∀ w cs → parityCoefficient w (0 ∷ cs) ≡ parityCoefficient w cs
parity-zero [] cs = refl
parity-zero (a ∷ w) cs = sumSteps-cong cs _ _ λ s →
  cong (equal a (cost s) and_) (parity-zero w (source s))

data Perm : List ℕ → List ℕ → Type where
  prefl : ∀ {cs} → Perm cs cs
  pcons : ∀ c {cs ds} → Perm cs ds → Perm (c ∷ cs) (c ∷ ds)
  pswap : ∀ a b cs → Perm (a ∷ b ∷ cs) (b ∷ a ∷ cs)
  ptrans : ∀ {cs ds es} → Perm cs ds → Perm ds es → Perm cs es

psym : ∀ {cs ds} → Perm cs ds → Perm ds cs
psym prefl = prefl
psym (pcons c e) = pcons c (psym e)
psym (pswap a b cs) = pswap b a cs
psym (ptrans e f) = ptrans (psym f) (psym e)

pmap : ∀ f {cs ds} → Perm cs ds → Perm (map f cs) (map f ds)
pmap f prefl = prefl
pmap f (pcons c e) = pcons (f c) (pmap f e)
pmap f (pswap a b cs) = pswap (f a) (f b) (map f cs)
pmap f (ptrans e g) = ptrans (pmap f e) (pmap f g)

pprefix : ∀ ps {cs ds} → Perm cs ds → Perm (ps ++ cs) (ps ++ ds)
pprefix [] e = e
pprefix (p ∷ ps) e = pcons p (pprefix ps e)

move : ∀ c ps ds → Perm (ps ++ c ∷ ds) (c ∷ (ps ++ ds))
move c [] ds = prefl
move c (p ∷ ps) ds = ptrans (pcons p (move c ps ds)) (pswap p c (ps ++ ds))

Equivalent : List ℕ → List ℕ → Type
Equivalent cs ds = ∀ w ps → parityCoefficient w (ps ++ cs) ≡ parityCoefficient w (ps ++ ds)

equivalent-cons : ∀ c {cs ds} → Equivalent cs ds → Equivalent (c ∷ cs) (c ∷ ds)
equivalent-cons c {cs} {ds} e w ps = cong (parityCoefficient w) (sym (++-assoc ps (c ∷ []) cs))
  ∙ e w (ps ++ c ∷ []) ∙ cong (parityCoefficient w) (++-assoc ps (c ∷ []) ds)

permutes : ∀ {cs ds} → Perm cs ds → Equivalent cs ds
permutes prefl w ps = refl
permutes (pcons c e) = equivalent-cons c (permutes e)
permutes (pswap a b cs) w ps = parity-swap-under w ps a b cs
permutes (ptrans e f) w ps = permutes e w ps ∙ permutes f w ps

equivalent-zero : ∀ cs → Equivalent (0 ∷ cs) cs
equivalent-zero cs w ps = permutes (move 0 ps cs) w [] ∙ parity-zero w (ps ++ cs)

equivalent-trans : ∀ {cs ds es} → Equivalent cs ds → Equivalent ds es → Equivalent cs es
equivalent-trans e f w ps = e w ps ∙ f w ps

equivalent-path : ∀ {cs ds} → cs ≡ ds → Equivalent cs ds
equivalent-path p w ps = cong (λ cs → parityCoefficient w (ps ++ cs)) p

opaque
  actual : ∀ n cs ds → Equivalent cs ds → ∀ a
    → Actual.coefficient n cs a ≡ Actual.coefficient n ds a
  actual n cs ds same = equal-on-admissibles (Dual.coefficient n cs) (Dual.coefficient n ds) λ I →
    Actual.on-admissible n cs I ∙ same (I .fst) [] ∙ sym (Actual.on-admissible n ds I)
