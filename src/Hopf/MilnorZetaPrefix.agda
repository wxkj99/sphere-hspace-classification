{-# OPTIONS --safe --lossy-unification #-}
module Hopf.MilnorZetaPrefix where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Hopf.Dimensions using (pow2)

private
  variable
    ℓ ℓ' : Level

snoc : ∀ {A : Type ℓ} {n} → Vec A n → A → Vec A (suc n)
snoc [] a = a ∷ []
snoc (x ∷ xs) a = x ∷ snoc xs a

reverse : ∀ {A : Type ℓ} {n} → Vec A n → Vec A n
reverse [] = []
reverse (x ∷ xs) = snoc (reverse xs) x

map-snoc : ∀ {A : Type ℓ} {B : Type ℓ'} (f : A → B) {n} (xs : Vec A n) a
  → map f (snoc xs a) ≡ snoc (map f xs) (f a)
map-snoc f [] a = refl
map-snoc f (x ∷ xs) a = cong (f x ∷_) (map-snoc f xs a)

map-reverse : ∀ {A : Type ℓ} {B : Type ℓ'} (f : A → B) {n} (xs : Vec A n)
  → map f (reverse xs) ≡ reverse (map f xs)
map-reverse f [] = refl
map-reverse f (x ∷ xs) = map-snoc f (reverse xs) x
  ∙ cong (λ ys → snoc ys (f x)) (map-reverse f xs)

-- Prefixes are stored in descending order: [ξ_N,...,ξ_1].  Thus the
-- correction for the next generator pairs ξ_{N+1-i} with ζ_i.
module At (R : CommRing ℓ) where
  A = fst R
  open CommRingStr (snd R)
  open Exponentiation R

  pairs : ∀ {n} → ℕ → Vec A n → Vec A n → A
  pairs k [] [] = 0r
  pairs k (x ∷ xs) (z ∷ zs) = (x ^ pow2 k) · z + pairs (suc k) xs zs

  correction : ∀ {n} → Vec A n → Vec A n → A
  correction xs zs = pairs 1 xs (reverse zs)

  zeta : ∀ {n} → Vec A n → Vec A n
  zeta [] = []
  zeta (x ∷ xs) = (x + correction xs (zeta xs)) ∷ zeta xs

  xi : ∀ {n} → Vec A n → Vec A n
  xi [] = []
  xi (z ∷ zs) = (z - correction (xi zs) zs) ∷ xi zs

  private
    cancel-right : ∀ x y → (x + y) - y ≡ x
    cancel-right x y = sym (+Assoc x y (- y))
      ∙ cong (x +_) (+InvR y) ∙ +IdR x

    cancel-left : ∀ x y → (x - y) + y ≡ x
    cancel-left x y = sym (+Assoc x (- y) y)
      ∙ cong (x +_) (+InvL y) ∙ +IdR x

  opaque
    xi-zeta : ∀ {n} (xs : Vec A n) → xi (zeta xs) ≡ xs
    xi-zeta [] = refl
    xi-zeta (x ∷ xs) = cong₂ _∷_
      (cong (λ ys → (x + correction xs (zeta xs)) - correction ys (zeta xs)) (xi-zeta xs)
        ∙ cancel-right x (correction xs (zeta xs))) (xi-zeta xs)

    zeta-xi : ∀ {n} (zs : Vec A n) → zeta (xi zs) ≡ zs
    zeta-xi [] = refl
    zeta-xi (z ∷ zs) = cong₂ _∷_
      (cong (λ ys → (z - correction (xi zs) zs) + correction (xi zs) ys) (zeta-xi zs)
        ∙ cancel-left z (correction (xi zs) zs)) (zeta-xi zs)

  change : ∀ n → Iso (Vec A n) (Vec A n)
  Iso.fun (change n) = zeta
  Iso.inv (change n) = xi
  Iso.sec (change n) = zeta-xi
  Iso.ret (change n) = xi-zeta

module Natural {R : CommRing ℓ} {S : CommRing ℓ'} (h : CommRingHom R S) where
  module A = At R
  module B = At S
  open CommRingStr (snd S)
  open IsCommRingHom (snd h)
  f = fst h

  power : ∀ x n → f (Exponentiation._^_ R x n) ≡ Exponentiation._^_ S (f x) n
  power x zero = pres1
  power x (suc n) = pres· x (Exponentiation._^_ R x n)
    ∙ cong (f x ·_) (power x n)

  pairs : ∀ {n} k (xs zs : Vec (fst R) n)
    → f (A.pairs k xs zs) ≡ B.pairs k (map f xs) (map f zs)
  pairs k [] [] = pres0
  pairs k (x ∷ xs) (z ∷ zs) = pres+ _ _
    ∙ cong₂ _+_ (pres· _ _ ∙ cong (_· f z) (power x (pow2 k))) (pairs (suc k) xs zs)

  correction : ∀ {n} (xs zs : Vec (fst R) n)
    → f (A.correction xs zs) ≡ B.correction (map f xs) (map f zs)
  correction xs zs = pairs 1 xs (reverse zs)
    ∙ cong (B.pairs 1 (map f xs)) (map-reverse f zs)

  opaque
    zeta : ∀ {n} (xs : Vec (fst R) n) → map f (A.zeta xs) ≡ B.zeta (map f xs)
    zeta [] = refl
    zeta (x ∷ xs) = cong₂ _∷_
      (pres+ _ _ ∙ cong (f x +_) (correction xs (A.zeta xs)
        ∙ cong (B.correction (map f xs)) (zeta xs))) (zeta xs)

    xi : ∀ {n} (zs : Vec (fst R) n) → map f (A.xi zs) ≡ B.xi (map f zs)
    xi [] = refl
    xi (z ∷ zs) = cong₂ _∷_
      (pres+ _ _ ∙ cong (f z +_) (pres- _
        ∙ cong -_ (correction (A.xi zs) zs
          ∙ cong (λ xs → B.correction xs (map f zs)) (xi zs)))) (xi zs)
