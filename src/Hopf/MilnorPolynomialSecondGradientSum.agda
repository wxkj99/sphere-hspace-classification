{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialSecondGradientSum where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Cubical.Data.FinData.Properties using (injSucFin; znots; snotz)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as Empty
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.Ring using (module RingTheory)
import Hopf.MilnorZetaProfileSums as Sums

module At {ℓ} (R : CommRing ℓ) where
  module S = Sums.At R
  open CommRingStr (snd R)
  open RingTheory (CommRing→Ring R) using (0LeftAnnihilates)
  A = fst R

  only : ∀ n (f : Fin n → A) k a → f k ≡ a
    → (∀ i → ¬ (i ≡ k) → f i ≡ 0r) → S.sum n f ≡ a
  only (suc n) f fz a hit miss = cong₂ _+_ hit
    (S.all-zero n (λ i → f (fs i)) (λ i → miss (fs i) snotz)) ∙ +IdR a
  only (suc n) f (fs k) a hit miss = cong₂ _+_ (miss fz znots)
    (only n (λ i → f (fs i)) k a hit (λ i apart → miss (fs i) (λ same → apart (injSucFin same)))) ∙ +IdL a

  two : ∀ n (f : Fin n → A) i j → ¬ (i ≡ j) → ∀ a b → f i ≡ a → f j ≡ b
    → (∀ k → ¬ (k ≡ i) → ¬ (k ≡ j) → f k ≡ 0r) → S.sum n f ≡ a + b
  two (suc n) f fz fz apart a b hi hj miss = Empty.rec (apart refl)
  two (suc n) f fz (fs j) apart a b hi hj miss = cong₂ _+_ hi
    (only n (λ k → f (fs k)) j b hj (λ k ne → miss (fs k) snotz (λ same → ne (injSucFin same))))
  two (suc n) f (fs i) fz apart a b hi hj miss = cong₂ _+_ hj
    (only n (λ k → f (fs k)) i a hi (λ k ne → miss (fs k) (λ same → ne (injSucFin same)) snotz)) ∙ +Comm b a
  two (suc n) f (fs i) (fs j) apart a b hi hj miss = cong₂ _+_ (miss fz znots znots)
    (two n (λ k → f (fs k)) i j (λ same → apart (cong fs same)) a b hi hj
      (λ k ni nj → miss (fs k) (λ same → ni (injSucFin same)) (λ same → nj (injSucFin same)))) ∙ +IdL (a + b)

  multiply-right : ∀ n f q → S.sum n f · q ≡ S.sum n (λ i → f i · q)
  multiply-right zero f q = 0LeftAnnihilates q
  multiply-right (suc n) f q = ·DistL+ (f fz) (S.sum n (λ i → f (fs i))) q
    ∙ cong (f fz · q +_) (multiply-right n (λ i → f (fs i)) q)

  product : ∀ n m f g → S.sum n f · S.sum m g ≡ S.sum n (λ i → S.sum m (λ k → f i · g k))
  product n m f g = multiply-right n f (S.sum m g)
    ∙ S.congruent n _ _ (λ i → S.multiply m (f i) g)

  map : (f : A → A) → f 0r ≡ 0r → (∀ a b → f (a + b) ≡ f a + f b)
    → ∀ n g → f (S.sum n g) ≡ S.sum n (λ i → f (g i))
  map f f0 fadd zero g = f0
  map f f0 fadd (suc n) g = fadd (g fz) (S.sum n (λ i → g (fs i)))
    ∙ cong (f (g fz) +_) (map f f0 fadd n (λ i → g (fs i)))
