{-# OPTIONS --safe --cubical #-}
module Sphere.MooreFinalPath where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Function
open import Cubical.Foundations.GroupoidLaws
open import Cubical.Foundations.Path using (PathP≡compPath)

private
  variable
    ℓ ℓ' ℓ'' : Level
    A : Type ℓ
    B : Type ℓ'
    D : Type ℓ''

-- The three side fillers share their bottom face.  Filling in that
-- direction compares them without assuming that degenerate hcomps reduce.
opaque
  cong-comp-square : (f : B → D) (g : A → B)
    {x y z : A} (p : x ≡ y) (q : y ≡ z)
    → PathP (λ k → cong (f ∘ g) (p ∙ q)
                     ≡ cong-∙ f (cong g p) (cong g q) k)
        (cong (λ (r : g x ≡ g z) → cong f r) (cong-∙ g p q))
        (cong-∙ (f ∘ g) p q)
  cong-comp-square f g {x = x} p q k j i =
    hcomp (λ t → λ
      { (k = i0) → f (cong-∙∙-filler g refl p q t j i)
      ; (k = i1) → cong-∙∙-filler (f ∘ g) refl p q t j i
      ; (j = i0) → f (g (compPath-filler p q t i))
      ; (j = i1) → cong-∙∙-filler f refl (cong g p) (cong g q) t k i
      ; (i = i0) → f (g x)
      ; (i = i1) → f (g (q t))
      }) (f (g (p i)))

  cong-cancel-square : (f : A → B) {x y : A} (p : x ≡ y)
    → PathP (λ k → cong-∙ f p (sym p) k ≡ refl)
        (cong (cong f) (rCancel p)) (rCancel (cong f p))
  cong-cancel-square f {x = x} p k j i =
    hcomp (λ t → λ
      { (k = i0) → f (rCancel-filler p t j i)
      ; (k = i1) → rCancel-filler (cong f p) t j i
      ; (j = i0) → cong-∙∙-filler f refl p (sym p) t k i
      ; (j = i1) → f x
      ; (i = i0) → f x
      ; (i = i1) → f (p (~ t ∧ ~ j))
      }) (f (p (i ∧ ~ j)))

  cong-rUnit-square : (f : A → B) {x y : A} (p : x ≡ y)
    → PathP (λ k → cong f p ≡ cong-∙ f p refl k)
        (cong (cong f) (rUnit p)) (rUnit (cong f p))
  cong-rUnit-square f p k j i =
    cong-∙∙-filler f refl p refl j k i

-- Ordinary concatenation formulations of the same squares.
opaque
  C : (g : A → B) (k : B → D)
    {x y z : A} (p : x ≡ y) (q : y ≡ z)
    → cong (cong k) (cong-∙ g p q)
        ∙ cong-∙ k (cong g p) (cong g q)
      ≡ cong-∙ (k ∘ g) p q
  C g k p q = transport
    (PathP≡compPath
      (cong (cong k) (cong-∙ g p q))
      (cong-∙ k (cong g p) (cong g q))
      (cong-∙ (k ∘ g) p q))
    (cong-comp-square k g p q)

  R : (k : A → B) {x y : A} (p : x ≡ y)
    → cong (cong k) (rCancel p)
      ≡ cong-∙ k p (sym p) ∙ rCancel (cong k p)
  R k p t j =
    hcomp (λ s → λ
      { (t = i0) → cong (cong k) (rCancel p) j
      ; (t = i1) → compPath-filler
          (cong-∙ k p (sym p)) (rCancel (cong k p)) s j
      ; (j = i0) → cong k (p ∙ sym p)
      ; (j = i1) → cong-cancel-square k p t (~ t ∨ s)
      }) (cong-cancel-square k p (t ∧ j) (~ t ∧ j))

  cong-rUnit : (k : A → B) {x y : A} (p : x ≡ y)
    → cong (cong k) (rUnit p) ∙ cong-∙ k p refl
      ≡ rUnit (cong k p)
  cong-rUnit k p = transport
    (PathP≡compPath
      (cong (cong k) (rUnit p))
      (cong-∙ k p refl)
      (rUnit (cong k p)))
    (cong-rUnit-square k p)
