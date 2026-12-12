{-# OPTIONS --safe #-}
module Hopf.StableRecognitionIndices where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.List.Base using (List; []; _∷_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; isSetℕ; inj-m+)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Nat.Bijections.Product using (ℕ×ℕ≅ℕ)
open import Cubical.Data.Sigma using (_×_; Σ≡Prop)
open import Cubical.Data.Unit using (Unit; tt; isPropUnit)
import Cubical.Data.Empty as ⊥
import Hopf.AdemPresentation as A
import Cubical.HITs.SetQuotients as Q

Weight : List ℕ → ℕ
Weight [] = 0
Weight (a ∷ w) = a + Weight w

-- Empty word denotes the unit Sq^0. Products act from the right.
rawWord : (w : List ℕ) → A.Raw (Weight w)
rawWord [] = A.sq 0
rawWord (a ∷ w) = A.mul (A.sq a) (rawWord w)

Admissible : List ℕ → Type
Admissible [] = Unit
Admissible (a ∷ []) = 0 < a
Admissible (a ∷ b ∷ w) = (b + b ≤ a) × Admissible (b ∷ w)

admissibleProp : (w : List ℕ) → isProp (Admissible w)
admissibleProp [] = isPropUnit
admissibleProp (a ∷ []) = isProp≤
admissibleProp (a ∷ b ∷ w) = isProp× isProp≤ (admissibleProp (b ∷ w))

head-positive : ∀ a w → Admissible (a ∷ w) → 0 < a
head-positive a [] p = p
head-positive a (b ∷ w) (ab , rest) = <≤-trans (head-positive b w rest) (≤-trans ≤SumLeft ab)

excess : List ℕ → ℕ
excess [] = 0
excess (a ∷ w) = a ∸ Weight w

excess≤weight : (w : List ℕ) → excess w ≤ Weight w
excess≤weight [] = ≤-refl
excess≤weight (a ∷ w) = ≤-trans (∸-≤ a (Weight w)) ≤SumLeft

Adm : ℕ → Type
Adm r = Σ[ w ∈ List ℕ ] (Admissible w × (Weight w ≡ r))

evalAdm : ∀ {r} → Adm r → A.Op r
evalAdm (w , _ , p) = Q.[ subst A.Raw p (rawWord w) ]

sumAdm : ∀ {r} → List (Adm r) → A.Op r
sumAdm [] = A.zeroOp
sumAdm (x ∷ xs) = evalAdm x A.+A sumAdm xs

Gen : ℕ → Type
Gen m = Σ[ w ∈ List ℕ ] (Admissible w × (excess w < m))

-- Use a canonical ordering for commutative polynomial monomials. Repetitions
-- are allowed; the injective Cantor pairing codes arbitrary natural lists.
code : List ℕ → ℕ
code [] = 0
code (a ∷ w) = suc (Iso.fun ℕ×ℕ≅ℕ (a , code w))

Sorted : ∀ {m} → List (Gen m) → Type
Sorted [] = Unit
Sorted (_ ∷ []) = Unit
Sorted (x ∷ y ∷ xs) = (code (x .fst) ≤ code (y .fst)) × Sorted (y ∷ xs)

sortedProp : ∀ {m} (xs : List (Gen m)) → isProp (Sorted xs)
sortedProp [] = isPropUnit
sortedProp (_ ∷ []) = isPropUnit
sortedProp (x ∷ y ∷ xs) = isProp× isProp≤ (sortedProp (y ∷ xs))

gdegree : ∀ {m} → Gen m → ℕ
gdegree {m} x = m + Weight (x .fst)

degree : ∀ {m} → List (Gen m) → ℕ
degree [] = 0
degree (x ∷ []) = gdegree x
degree (x ∷ y ∷ xs) = gdegree x + degree (y ∷ xs)

Mon : (m d : ℕ) → Type
Mon m d = Σ[ xs ∈ List (Gen m) ] (Sorted xs × (degree xs ≡ d))

positive-degree : ∀ {m} x (xs : List (Gen m)) → m ≤ degree (x ∷ xs)
positive-degree x [] = ≤SumLeft
positive-degree x (y ∷ xs) = ≤-trans ≤SumLeft ≤SumLeft

module Window (m r : ℕ) (positive : 0 < m) (stable : r < m) where
  entry : Adm r → Gen m
  entry (w , a , d) = w , a , ≤<-trans (excess≤weight w) (subst (_< m) (sym d) stable)

  singleton : Adm r → Mon m (m + r)
  singleton I = (entry I ∷ []) , tt , cong (m +_) (I .snd .snd)

  private
    noUnit : 0 ≡ m + r → ⊥.⊥
    noUnit p = ¬-<-zero (subst (0 <_) (sym p) (<≤-trans positive ≤SumLeft))
    noProduct : (x y : Gen m) (xs : List (Gen m)) → degree (x ∷ y ∷ xs) ≡ m + r → ⊥.⊥
    noProduct x y xs p = <-asym (<-+ˡ {k = m} stable)
      (subst (m + m ≤_) p (≤-+-≤ ≤SumLeft (positive-degree y xs)))

  unpack : Mon m (m + r) → Adm r
  unpack ([] , _ , d) = ⊥.rec (noUnit d)
  unpack ((x ∷ []) , _ , d) = x .fst , x .snd .fst , inj-m+ {m = m} d
  unpack ((x ∷ y ∷ xs) , _ , d) = ⊥.rec (noProduct x y xs d)

  indices : Iso (Adm r) (Mon m (m + r))
  Iso.fun indices = singleton
  Iso.inv indices = unpack
  Iso.ret indices I = Σ≡Prop (λ w → isProp× (admissibleProp w) (isSetℕ _ _)) refl
  Iso.sec indices ([] , _ , d) = ⊥.rec (noUnit d)
  Iso.sec indices ((x ∷ []) , _ , d) = Σ≡Prop (λ xs → isProp× (sortedProp xs) (isSetℕ _ _))
    (cong (_∷ []) (Σ≡Prop (λ w → isProp× (admissibleProp w) isProp≤) refl))
  Iso.sec indices ((x ∷ y ∷ xs) , _ , d) = ⊥.rec (noProduct x y xs d)
