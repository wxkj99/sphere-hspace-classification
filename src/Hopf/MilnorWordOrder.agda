{-# OPTIONS --safe #-}
module Hopf.MilnorWordOrder where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Nat.Order using (_<_; <-trans; _≟_; lt; eq; gt)
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Sum using (_⊎_; inl; inr)
open import Cubical.Data.Sigma using (Σ≡Prop)
open import Hopf.StableRecognitionIndices using (Adm; Admissible; head-positive)
open import Hopf.MilnorFiniteAdmissibles using (tail-admissible; admProp; discreteAdm)
open import Hopf.MilnorDyadicTrajectories using (Above; beyond; larger; later)
import Hopf.MilnorTriangularLists as Triangle

above-trans : ∀ {v w u} → Above v w → Above w u → Above v u
above-trans (beyond p) ()
above-trans (larger p) (beyond q) = beyond (<-trans q p)
above-trans (larger p) (larger q) = larger (<-trans q p)
above-trans (larger p) (later q) = larger p
above-trans (later p) (beyond q) = beyond q
above-trans (later p) (larger q) = larger q
above-trans (later p) (later q) = later (above-trans p q)

word-compare : ∀ v w → Admissible v → Admissible w
  → (v ≡ w) ⊎ (Above v w ⊎ Above w v)
word-compare [] [] av aw = inl refl
word-compare [] (b ∷ w) av aw = inr (inr (beyond (head-positive b w aw)))
word-compare (a ∷ v) [] av aw = inr (inl (beyond (head-positive a v av)))
word-compare (a ∷ v) (b ∷ w) av aw with a ≟ b
... | lt p = inr (inr (larger p))
... | gt p = inr (inl (larger p))
... | eq p with word-compare v w (tail-admissible a v av) (tail-admissible b w aw)
... | inl same = inl (cong₂ _∷_ p same)
... | inr (inl vw) = inr (inl (subst (λ c → Above (a ∷ v) (c ∷ w)) p (later vw)))
... | inr (inr wv) = inr (inr (subst (λ c → Above (c ∷ w) (a ∷ v)) p (later wv)))

Before : ∀ {n} → Adm n → Adm n → Type
Before I J = Above (I .fst) (J .fst)

adm-compare : ∀ {n} (I J : Adm n) → (I ≡ J) ⊎ (Before I J ⊎ Before J I)
adm-compare {n} I J with word-compare (I .fst) (J .fst) (I .snd .fst) (J .snd .fst)
... | inl same = inl (Σ≡Prop (admProp n) same)
... | inr result = inr result

module AdmissibleOrder (n : ℕ) = Triangle.Ordered (Adm n) (discreteAdm n) Before above-trans adm-compare

-- The transpose matrix uses the opposite order and the same finite
-- support argument, which gives spanning in the actual graded dual.
private
  swap-order : ∀ {n} (I J : Adm n) → (I ≡ J) ⊎ (Before J I ⊎ Before I J)
  swap-order I J with adm-compare I J
  ... | inl same = inl same
  ... | inr (inl ij) = inr (inr ij)
  ... | inr (inr ji) = inr (inl ji)

module OppositeOrder (n : ℕ) = Triangle.Ordered (Adm n) (discreteAdm n)
  (λ I J → Before J I) (λ {x} {y} {z} xy yz → above-trans yz xy)
  (λ I J → swap-order I J)
