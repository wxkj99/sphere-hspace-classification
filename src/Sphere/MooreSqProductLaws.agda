{-# OPTIONS --safe --cubical --lossy-unification #-}
module Sphere.MooreSqProductLaws where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.Pointed
open import Cubical.Data.Nat
open import Cubical.HITs.SmashProduct
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
open import Cubical.Algebra.CommRing.Instances.IntMod using (ℤ/2Ring)
open import Cubical.Homotopy.EilenbergMacLane.Base
open import Cubical.Homotopy.EilenbergMacLane.CupProduct
  using (_⌣ₖ_; ⌣ₖ-0ₖ; 0ₖ-⌣ₖ; assoc⌣ₖ)
open import Cubical.Homotopy.EilenbergMacLane.Order2 using (⌣ₖ-commℤ/2)

open PlusBis

cup : (n m : ℕ) → EM ℤ/2 n → EM ℤ/2 m → EM ℤ/2 (n +' m)
cup n m = _⌣ₖ_ {G'' = ℤ/2Ring} {n = n} {m = m}

-- Define the external product first on the two-basepoint smash HIT.
-- Composing with ⋀→Smash supplies the corner coherence for the cofibre model.
external-raw : {A B : Pointed₀} (n m : ℕ)
  → A →∙ EM∙ ℤ/2 n → B →∙ EM∙ ℤ/2 m → Smash A B → EM ℤ/2 (n +' m)
external-raw n m f g basel = 0ₖ (n +' m)
external-raw n m f g baser = 0ₖ (n +' m)
external-raw n m f g (proj x y) = cup n m (fst f x) (fst g y)
external-raw n m f g (gluel x i) =
  (cong (cup n m (fst f x)) (snd g) ∙ ⌣ₖ-0ₖ n m (fst f x)) i
external-raw n m f g (gluer y i) =
  (cong (λ u → cup n m u (fst g y)) (snd f) ∙ 0ₖ-⌣ₖ n m (fst g y)) i

external∙ : {A B : Pointed₀} (n m : ℕ)
  → A →∙ EM∙ ℤ/2 n → B →∙ EM∙ ℤ/2 m → (A ⋀∙ B) →∙ EM∙ ℤ/2 (n +' m)
external∙ n m f g = external-raw n m f g ∘ ⋀→Smash , refl

opaque
  cup-assoc-degree : (n m l : ℕ)
    (u : EM ℤ/2 n) (v : EM ℤ/2 m) (w : EM ℤ/2 l)
    → cup (n +' m) l (cup n m u v) w
     ≡ subst (EM ℤ/2) (+'-assoc n m l) (cup n (m +' l) u (cup m l v w))
  cup-assoc-degree n m l u v w = assoc⌣ₖ {G'' = ℤ/2Ring} n m l u v w

  cup-comm-degree : (n m : ℕ) (u : EM ℤ/2 n) (v : EM ℤ/2 m)
    → cup n m u v ≡ subst (EM ℤ/2) (+'-comm m n) (cup m n v u)
  cup-comm-degree n m u v = ⌣ₖ-commℤ/2 n m u v

opaque
  erase-EM-degree-loop : (n : ℕ) (p : n ≡ n) (x : EM ℤ/2 n)
    → subst (EM ℤ/2) p x ≡ x
  erase-EM-degree-loop n p x =
    cong (λ q → subst (EM ℤ/2) q x) (isSetℕ n n p refl) ∙ transportRefl x

