{-# OPTIONS --safe --cubical --guardedness --no-import-sorts #-}
module Sphere.Lattice.Product where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Interpolate using (interpolateI)
open import Cubical.HITs.Susp.Base using (north)
open import Sphere.Lattice.Sum
open import Sphere.Lattice.Table
open import Sphere.Lattice.Color
open import Sphere.Lattice.Samples

private
  equal : ∀ {i j k} → i ≐ᴵ j → j ≐ᴵ k → i ≐ᴵ k
  equal rflᴵ h = h

  same-color : ∀ {a b} → a ≐ b → color a ≐ᴵ color b
  same-color rfl = rflᴵ

module On {n : Dim} (R : Rows n) (cert : Table.Certificate n R)
          (k : N) (wide : suc (rank n) · (2 · (suc (rank n) · 2)) < suc (card k)) where
  d = sucD n
  open Chart k
  open Paint R cert k wide using (label; shared; unitˡ; unitʳ) renaming (axis to unit)

  opaque
    output : Box d → Box d → Coordinates d
    output xs ys j = evaluate d xs λ x → evaluate d ys λ y → color (label x y j)

    rule : ∀ xs ys j → output xs ys j ≐ᴵ
      (evaluate d xs λ x → evaluate d ys λ y → color (label x y j))
    rule xs ys j = rflᴵ

  private
    interior : ∀ xs ys (p : Patch d xs) (q : Patch d ys) → Edge p → Edge q →
      IsOne (∂ d (output xs ys))
    interior xs ys p q a b =
      shared (start p) (start q) (axis a) (axis b)
        (size p corner) (size q corner) (fixed a corner) (fixed b corner) λ t h →
        let j = tail t; c = color (head t) in
        saturated d (output xs ys) j (ends (head t) _ (equal (rule xs ys j)
          (constant p (λ x → evaluate d ys λ y → color (label x y j)) c λ u →
            constant q (λ y → color (label (sample p u) y j)) c λ v →
            same-color (h (sample p u) (sample q v)
              (size p u) (size q v) (near-to p u) (near-to q v)))))
      where corner = repeat d plus

    image : (xs ys : Box d) → Boundary d xs → Boundary d ys → Sphere d
    image xs ys a b = shell d (output xs ys)
      (faces a (λ ws → ∂ d (output ws ys)) λ x p f →
        faces b (λ ws → ∂ d (output x ws)) λ y q g → interior x y p q f g)

  product : Sphere d → Sphere d → Sphere d
  product x y = realize d (λ xs a → realize d (λ ys b → image xs ys a b) y) x

  private
    lift-left : ∀ xs (p : Patch d xs) (a : Edge p) →
      output (pole n plus) xs (tail (axis a)) ≐ᴵ color (head (axis a))
    lift-left xs p a = equal (rule (pole n plus) xs j) (equal
      (center-eval n (λ v → evaluate d xs λ y → color (label ((plus ,ᵇ r) ∷ v) y j)))
      (constant p (λ y → color (label unit y j)) _ λ w →
        same-color (unitˡ (sample p w) (axis a) (fixed a w))))
      where j = tail (axis a)

    lift-right : ∀ xs (p : Patch d xs) (a : Edge p) →
      output xs (pole n plus) (tail (axis a)) ≐ᴵ color (head (axis a))
    lift-right xs p a = equal (rule xs (pole n plus) j)
      (constant p (λ y → evaluate d (pole n plus) λ v → color (label y v j)) _ λ w → equal
        (center-eval n (λ v → color (label (sample p w) ((plus ,ᵇ r) ∷ v) j)))
        (same-color (unitʳ (sample p w) (axis a) (fixed a w))))
      where j = tail (axis a)

    deform : ∀ d (g : Box d → Coordinates d)
      → (∀ xs (p : Patch d xs) (a : Edge p) → g xs (tail (axis a)) ≐ᴵ color (head (axis a)))
      → (xs : Box d) → Boundary d xs → I → Sphere d
    deform d g h xs b i = shell d (val xs)
      (faces b (λ ys → ∂ d (val ys)) λ ys p a →
        saturated d (val ys) (tail (axis a))
          (ends (head (axis a)) _ (agree i (h ys p a) (projected a))))
      where
      val : Box d → Coordinates d
      val ys j = interpolateI i (g ys j) (project d ys j)

  left-unit : ∀ x → product north x ≡ x
  left-unit x = (λ i → realize d (λ ys b → deform d (output (pole n plus)) lift-left ys b i) x)
    ∙ standard-realizes d (λ y → y) x

  right-unit : ∀ x → product x north ≡ x
  right-unit x = (λ i → realize d (λ ys b → deform d (λ us → output us (pole n plus)) lift-right ys b i) x)
    ∙ standard-realizes d (λ y → y) x

  coherence : left-unit north ≡ right-unit north
  coherence = refl
