{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Lattice.Color where

open import Cubical.Foundations.Prelude using (SSet; ℓ-zero)
open import Sphere.Lattice.Sum
open import Sphere.Lattice.Table
open import Sphere.Lattice.Margin

private
  choose : N → N → Bit
  choose a b with compare b a
  ... | inl p = plus
  ... | inr p = minus

  chosen : ∀ {n} (f : Axis n → N) t → card (f (revAxis t)) < card (f t)
    → choose (f (plus ,ᵇ tail t)) (f (minus ,ᵇ tail t)) ≐ head t
  chosen f (plus ,ᵇ i) p with compare (f (minus ,ᵇ i)) (f (plus ,ᵇ i))
  ... | inl q = rfl
  ... | inr q = absurd (<-irrefl (trans p (trans (≤-suc ≤-refl) q)))
  chosen f (minus ,ᵇ i) p with compare (f (minus ,ᵇ i)) (f (plus ,ᵇ i))
  ... | inl q = absurd (<-irrefl (trans p q))
  ... | inr q = rfl

  blank-sum : ∀ n (f : Ix n → ℕ) → sum n (λ i → f i · mag (blank n i)) ≡ 0
  blank-sum zeroD f = refl
  blank-sum (sucD n) f = cong₂ _+_ (sym (0≡m·0 (f first))) (blank-sum n λ i → f (next i))

module Paint {n : Dim} (R : Rows n) (cert : Table.Certificate n R)
             (k : N) (wide : suc (rank n) · (2 · (suc (rank n) · 2)) < suc (card k)) where
  open Table n R
  open Certificate cert

  r = s k
  u = card r
  axis = real {n} r

  opaque
    label : V → V → Ix d → Bit
    label x y i = choose (mul x y (plus ,ᵇ i)) (mul x y (minus ,ᵇ i))

  Hit : V → T → SSet ℓ-zero
  Hit x t = x (tail t) ≐ (head t ,ᵇ r)

  coherent : V → V → T → SSet ℓ-zero
  coherent x y t = ∀ u v → Bound u (card r) → Bound v (card r) →
    (∀ i → Near (x i) (u i) ×ᵇ Near (u i) (x i)) →
    (∀ i → Near (y i) (v i) ×ᵇ Near (v i) (y i)) →
    label u v (tail t) ≐ head t

  opaque
    unfolding label
    private
      favorable : ∀ y t → Hit y t → measure y t ≡ u
      favorable y (plus ,ᵇ i) p = read-cong (λ a → card (slot (head a) (tail a))) p
      favorable y (minus ,ᵇ i) p = read-cong (λ a → card (slot (flip (head a)) (tail a))) p

      against : ∀ y t → Hit y t → measure y (revAxis t) ≡ 0
      against y (plus ,ᵇ i) p = read-cong (λ a → card (slot (flip (head a)) (tail a))) p
      against y (minus ,ᵇ i) p = read-cong (λ a → card (slot (head a) (tail a))) p

      classify : ∀ x y t → card (mul x y t) ≡ u · u → card (mul x y (revAxis t)) ≡ 0
        → label x y (tail t) ≐ head t
      classify x y t p q = chosen (mul x y) t
        (trans (s≤ (by-eq q)) (trans (s≤ z≤) (by-eq (sym p))))

      left : ∀ y t → card (mul axis y t) ≡ measure y t · u
      left y t = cong (measure y t · u +_)
        (blank-sum n (λ i → measure y (A (next i) (head (axis (next i))) t))) ∙ +-zero _

    unitˡ : ∀ y t → Hit y t → label axis y (tail t) ≐ head t
    unitˡ y t p = classify axis y t
      (left y t ∙ cong (_· u) (favorable y t p))
      (left y (revAxis t) ∙ cong (_· u) (against y t p))

    unitʳ : ∀ y t → Hit y t → label y axis (tail t) ≐ head t
    unitʳ y (plus ,ᵇ i) p = classify y axis (plus ,ᵇ i)
      (scalar r y i plus ∙ read-cong (λ a → card (slot ((head a * plus) * plus) r) · mag a) p)
      (scalar r y i minus ∙ read-cong (λ a → card (slot ((head a * minus) * plus) r) · mag a) p)
    unitʳ y (minus ,ᵇ i) p = classify y axis (minus ,ᵇ i)
      (scalar r y i minus ∙ read-cong (λ a → card (slot ((head a * minus) * plus) r) · mag a) p)
      (scalar r y i plus ∙ read-cong (λ a → card (slot ((head a * plus) * plus) r) · mag a) p)

    shared : ∀ {Z : SSet ℓ-zero} x y a b → Bound x u → Bound y u → Hit x a → Hit y b →
      (∀ t → coherent x y t → Z) → Z
    shared x y a b lx ly hx hy next′ = margin (H ⊕ H) (width (rank d) (card k) wide) λ t p →
      next′ t λ v w h g l q → chosen (mul v w) t (protected t p v w g l q h ly)
      where
      H : N
      H = weight d ⊗ (r ⊕ r)
      open At.Pair R cert u x y lx (tail a) b (read-cong mag hx) (favorable y b hy) (against y b hy)
        using (margin; protected)
