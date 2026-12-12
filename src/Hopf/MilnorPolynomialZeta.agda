{-# OPTIONS --safe #-}
module Hopf.MilnorPolynomialZeta where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Isomorphism using (Iso)
open import Cubical.Data.Nat using (ℕ)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_; map)
open import Cubical.Algebra.CommRing
import Hopf.MilnorZetaPrefix as Prefix
open Prefix using (snoc; reverse; map-reverse)
import Hopf.MilnorPolynomialGenerators as Generators
import Hopf.MilnorPolynomialCompose as Compose

private
  variable ℓ ℓ' : Level

reverse-snoc : ∀ {A : Type ℓ} {n} (xs : Vec A n) a → reverse (snoc xs a) ≡ a ∷ reverse xs
reverse-snoc [] a = refl
reverse-snoc (x ∷ xs) a = cong (λ ys → snoc ys x) (reverse-snoc xs a)

reverse-reverse : ∀ {A : Type ℓ} {n} (xs : Vec A n) → reverse (reverse xs) ≡ xs
reverse-reverse [] = refl
reverse-reverse (x ∷ xs) = reverse-snoc (reverse xs) x ∙ cong (x ∷_) (reverse-reverse xs)

module Ascending (R : CommRing ℓ) where
  module P = Prefix.At R

  zeta xi : ∀ {n} → Vec (fst R) n → Vec (fst R) n
  zeta xs = reverse (P.zeta (reverse xs))
  xi xs = reverse (P.xi (reverse xs))

  xi-zeta : ∀ {n} (xs : Vec (fst R) n) → xi (zeta xs) ≡ xs
  xi-zeta xs = cong (λ ys → reverse (P.xi ys)) (reverse-reverse (P.zeta (reverse xs)))
    ∙ cong reverse (P.xi-zeta (reverse xs)) ∙ reverse-reverse xs

  zeta-xi : ∀ {n} (xs : Vec (fst R) n) → zeta (xi xs) ≡ xs
  zeta-xi xs = cong (λ ys → reverse (P.zeta ys)) (reverse-reverse (P.xi (reverse xs)))
    ∙ cong reverse (P.zeta-xi (reverse xs)) ∙ reverse-reverse xs

module Natural {R : CommRing ℓ} {S : CommRing ℓ'} (h : CommRingHom R S) where
  module A = Ascending R
  module B = Ascending S
  f = fst h

  zeta : ∀ {n} (xs : Vec (fst R) n) → map f (A.zeta xs) ≡ B.zeta (map f xs)
  zeta xs = map-reverse f (Prefix.At.zeta R (reverse xs))
    ∙ cong reverse (Prefix.Natural.zeta h (reverse xs))
    ∙ cong (λ ys → reverse (Prefix.At.zeta S ys)) (map-reverse f xs)

  xi : ∀ {n} (xs : Vec (fst R) n) → map f (A.xi xs) ≡ B.xi (map f xs)
  xi xs = map-reverse f (Prefix.At.xi R (reverse xs))
    ∙ cong reverse (Prefix.Natural.xi h (reverse xs))
    ∙ cong (λ ys → reverse (Prefix.At.xi S ys)) (map-reverse f xs)

-- These maps act on the actual finite DS polynomial ring used by the
-- actual-Dual representation. They are mutually inverse ring maps.
module At (N : ℕ) where
  open Generators.At N
  module C = Compose.At N
  module A = Ascending ring

  zetaImages xiImages : Vec P N
  zetaImages = A.zeta variables
  xiImages = A.xi variables

  toZeta toXi : P → P
  toZeta = substitute zetaImages
  toXi = substitute xiImages

  zetaHom xiHom : CommRingHom ring ring
  zetaHom = substitution zetaImages
  xiHom = substitution xiImages

  opaque
    xi-zeta : ∀ p → toXi (toZeta p) ≡ p
    xi-zeta p = C.composition xiImages zetaImages p
      ∙ cong (λ xs → substitute xs p)
        (Natural.zeta xiHom variables ∙ cong A.zeta (C.on-variables xiImages) ∙ A.zeta-xi variables)
      ∙ identity p

    zeta-xi : ∀ p → toZeta (toXi p) ≡ p
    zeta-xi p = C.composition zetaImages xiImages p
      ∙ cong (λ xs → substitute xs p)
        (Natural.xi zetaHom variables ∙ cong A.xi (C.on-variables zetaImages) ∙ A.xi-zeta variables)
      ∙ identity p

  change : Iso P P
  Iso.fun change = toZeta
  Iso.inv change = toXi
  Iso.sec change = zeta-xi
  Iso.ret change = xi-zeta
