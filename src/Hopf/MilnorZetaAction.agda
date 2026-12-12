{-# OPTIONS --safe --lossy-unification #-}
module Hopf.MilnorZetaAction where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; +-zero; +-suc) renaming (_+_ to _+ℕ_)
open import Cubical.Data.Vec.Base using (Vec; []; _∷_)
open import Cubical.Algebra.CommRing
open import Cubical.Algebra.CommRing.Properties using (module Exponentiation)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2CommRing)
open import Hopf.Dimensions using (pow2)
import Hopf.MilnorZetaPrefix as Prefix
open Prefix using (snoc; reverse)
import Hopf.MilnorFrobeniusRing as Frobenius

private variable ℓ : Level

-- The total right action is computed on a finite descending prefix.  The
-- implicit zeroth generator is one.  No independence of the generators is
-- required, so the result applies to the actual finite polynomial ring.
module At (R : CommRing ℓ) (constants : CommRingHom ℤ/2CommRing R) (t : fst R) where
  A = fst R
  open CommRingStr (snd R)
  open Exponentiation R
  module Z = Prefix.At R
  module F = Frobenius.At R constants

  first : ∀ {n} → Vec A n → A
  first [] = 1r
  first (x ∷ xs) = x

  last : ∀ {n} → A → Vec A n → A
  last p [] = p
  last p (x ∷ xs) = last x xs

  xiStep : ∀ {n} → Vec A n → Vec A n
  xiStep [] = []
  xiStep (x ∷ xs) = (x + ((first xs · first xs) · t)) ∷ xiStep xs

  zetaStep : ∀ {n} → Vec A n → Vec A n
  zetaStep [] = []
  zetaStep {suc n} (z ∷ zs) = (z + (t ^ pow2 n) · first (zetaStep zs)) ∷ zetaStep zs

  removeStep : ∀ {n} → Vec A n → Vec A n
  removeStep [] = []
  removeStep {suc n} (z ∷ zs) = (z + (t ^ pow2 n) · first zs) ∷ removeStep zs

  difference : ∀ {n} → ℕ → A → Vec A n → Vec A n
  difference k p [] = []
  difference k p (z ∷ zs) = (z + (t ^ pow2 k) · p) ∷ difference (suc k) z zs

  private
    cancel : ∀ a b → (a + b) + b ≡ a
    cancel a b = sym (+Assoc a b b) ∙ cong (a +_) (F.double b) ∙ +IdR a

    shuffle : ∀ a b c d → a + ((b + c) + d) ≡ (b + a) + (c + d)
    shuffle a b c d = cong (a +_) (sym (+Assoc b c d))
      ∙ +Assoc a b (c + d) ∙ cong (_+ (c + d)) (+Comm a b)

  opaque
    remove-total : ∀ {n} (zs : Vec A n) → removeStep (zetaStep zs) ≡ zs
    remove-total [] = refl
    remove-total {suc n} (z ∷ zs) = cong₂ _∷_
      (cancel z ((t ^ pow2 n) · first (zetaStep zs))) (remove-total zs)

    last-snoc : ∀ {n} p (zs : Vec A n) z → last p (snoc zs z) ≡ z
    last-snoc p [] z = refl
    last-snoc p (x ∷ xs) z = last-snoc x xs z

    last-reverse : ∀ {n} (zs : Vec A n) → last 1r (reverse zs) ≡ first zs
    last-reverse [] = refl
    last-reverse (z ∷ zs) = last-snoc 1r (reverse zs) z

    difference-snoc : ∀ {n} k p (zs : Vec A n) z
      → difference k p (snoc zs z)
        ≡ snoc (difference k p zs) (z + (t ^ pow2 (k +ℕ n)) · last p zs)
    difference-snoc k p [] z = cong (λ j → (z + (t ^ pow2 j) · p) ∷ []) (sym (+-zero k))
    difference-snoc {suc n} k p (x ∷ xs) z = cong ((x + (t ^ pow2 k) · p) ∷_)
      (difference-snoc (suc k) x xs z
        ∙ cong (λ j → snoc (difference (suc k) x xs) (z + (t ^ pow2 j) · last x xs))
          (sym (+-suc k n)))

    reverse-remove : ∀ {n} (zs : Vec A n)
      → reverse (removeStep zs) ≡ difference 0 1r (reverse zs)
    reverse-remove [] = refl
    reverse-remove {suc n} (z ∷ zs) = cong (λ us → snoc us (z + (t ^ pow2 n) · first zs))
      (reverse-remove zs)
      ∙ cong (λ a → snoc (difference 0 1r (reverse zs)) (z + (t ^ pow2 n) · a))
        (sym (last-reverse zs))
      ∙ sym (difference-snoc 0 1r (reverse zs) z)

    shifted-power : ∀ h x y → (x + ((y · y) · t)) ^ pow2 h
      ≡ (x ^ pow2 h) + ((y ^ pow2 (suc h)) · (t ^ pow2 h))
    shifted-power h x y = F.dyadic h x ((y · y) · t)
      ∙ cong ((x ^ pow2 h) +_) (^-ldist-· (y · y) t (pow2 h)
        ∙ cong (_· (t ^ pow2 h)) (^-ldist-· y y (pow2 h)
          ∙ ·-of-^-is-^-of-+ y (pow2 h) (pow2 h)))

  -- Adjacent terms telescope after Frobenius expands each shifted ξ.
  opaque
    telescope : ∀ {n} k p (xs zs : Vec A n)
      → ((first xs ^ pow2 (suc k)) · ((t ^ pow2 k) · p))
          + Z.pairs (suc k) (xiStep xs) zs
        ≡ Z.pairs (suc k) xs (difference k p zs)
          + (t ^ pow2 (k +ℕ n)) · last p zs
    telescope k p [] [] = +IdR _
      ∙ cong (_· ((t ^ pow2 k) · p)) (1ⁿ≡1 (pow2 (suc k)))
      ∙ ·IdL ((t ^ pow2 k) · p)
      ∙ cong (λ j → (t ^ pow2 j) · p) (sym (+-zero k))
      ∙ sym (+IdL _)
    telescope {suc n} k p (x ∷ xs) (z ∷ zs) =
      cong (edge +_) (cong (_+ tail) (cong (_· z) (shifted-power (suc k) x (first xs))
        ∙ ·DistL+ xp yp z ∙ cong ((xp · z) +_) (sym (·Assoc yp₀ tp₁ z))))
      ∙ shuffle edge (xp · z) next tail
      ∙ cong₂ _+_ (sym (·DistR+ xp z ((t ^ pow2 k) · p))) (telescope (suc k) z xs zs)
      ∙ +Assoc (xp · (z + (t ^ pow2 k) · p))
        (Z.pairs (suc (suc k)) xs (difference (suc k) z zs))
        ((t ^ pow2 (suc k +ℕ n)) · last z zs)
      ∙ cong (λ j → Z.pairs (suc k) (x ∷ xs) (difference k p (z ∷ zs))
        + (t ^ pow2 j) · last z zs) (sym (+-suc k n))
      where
      xp : A
      xp = x ^ pow2 (suc k)
      yp₀ : A
      yp₀ = first xs ^ pow2 (suc (suc k))
      tp₁ : A
      tp₁ = t ^ pow2 (suc k)
      yp : A
      yp = yp₀ · tp₁
      edge : A
      edge = xp · ((t ^ pow2 k) · p)
      next : A
      next = yp₀ · (tp₁ · z)
      tail : A
      tail = Z.pairs (suc (suc k)) (xiStep xs) zs

  opaque
    correction-total : ∀ {n} (xs zs : Vec A n)
      → ((first xs · first xs) · t) + Z.correction (xiStep xs) zs
        ≡ Z.correction xs (removeStep zs) + (t ^ pow2 n) · first zs
    correction-total {n} xs zs =
      cong (_+ Z.correction (xiStep xs) zs)
        (cong (λ a → a · t) (sym (cong (first xs ·_) (·IdR (first xs))))
          ∙ cong ((first xs ^ pow2 1) ·_) (sym (·IdR t) ∙ sym (·IdR (t · 1r))))
      ∙ telescope 0 1r xs (reverse zs)
      ∙ cong₂ _+_ (cong (Z.pairs 1 xs) (sym (reverse-remove zs)))
        (cong ((t ^ pow2 n) ·_) (last-reverse zs))

    zeta-total : ∀ {n} (xs : Vec A n) → Z.zeta (xiStep xs) ≡ zetaStep (Z.zeta xs)
    zeta-total [] = refl
    zeta-total {suc n} (x ∷ xs) = cong₂ _∷_ head-path (zeta-total xs)
      where
      zs : Vec A n
      zs = Z.zeta (xiStep xs)
      head-path : (x + ((first xs · first xs) · t)) + Z.correction (xiStep xs) zs
        ≡ (x + Z.correction xs (Z.zeta xs)) + (t ^ pow2 n) · first (zetaStep (Z.zeta xs))
      head-path = sym (+Assoc x ((first xs · first xs) · t) (Z.correction (xiStep xs) zs))
        ∙ cong (x +_) (correction-total xs zs)
        ∙ +Assoc x (Z.correction xs (removeStep zs)) ((t ^ pow2 n) · first zs)
        ∙ cong₂ _+_
          (cong (λ us → x + Z.correction xs us)
            (cong removeStep (zeta-total xs) ∙ remove-total (Z.zeta xs)))
          (cong (λ us → (t ^ pow2 n) · first us) (zeta-total xs))
