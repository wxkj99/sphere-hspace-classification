{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Lattice.Margin where

open import Cubical.Foundations.Prelude using (SSet; ℓ-zero)
open import Sphere.Lattice.Sum
open import Sphere.Lattice.Table

double-surplus : ∀ n k a (f g : Ix n → Ix n → ℕ) → (∀ i j → f i j ≤ g j i)
  → a + f k k ≤ g k k → a + sum n (λ i → sum n (f i)) ≤ sum n (λ i → sum n (g i))
double-surplus n k a f g h p = trans
  (surplus n (λ i → sum n (f i)) (λ i → sum n (λ j → g j i))
    (λ i → sum≤ n (f i) (λ j → g j i) (h i)) k a
    (surplus n (f k) (λ j → g j k) (h k) k a p))
  (by-eq (transpose n n (λ i j → g j i)))

private
  search : ∀ {Z : SSet ℓ-zero} n (f g : Ix n → N) →
    (∀ i → card (g i) < card (f i) → Z) → ((∀ i → card (f i) ≤ card (g i)) → Z) → Z
  search zeroD f g yes no = no λ ()
  search (sucD n) f g yes no with compare (f first) (g first)
  ... | inr p = yes first p
  ... | inl p = search n (λ i → f (next i)) (λ i → g (next i))
    (λ i → yes (next i)) (λ h → no λ { first → p ; (next i) → h i })

  reorder : ∀ a b c → a · b · c ≡ a · c · b
  reorder a b c = sym (·-assoc a b c) ∙ cong (a ·_) (·-comm b c) ∙ ·-assoc a c b

-- Off-diagonal terms contribute equally to the two counts.
module At {n : Dim} (R : Rows n) (cert : Table.Certificate n R) where
  open Table n R
  open Certificate cert

  delta : ∀ r (x y u v : V) (t : T) → Bound x r → Bound v r →
    (∀ i → Near (x i) (u i)) → (∀ i → Near (y i) (v i)) →
    card (mul x y t) ≤ rank d · (r + r) + card (mul u v t)
  delta r x y u v t h g p q = budget d
    (λ i → measure y (A i (head (x i)) t) · mag (x i))
    (λ i → measure v (A i (head (u i)) t) · mag (u i)) (r + r)
    λ i → row-step r (λ b → A i b t) (x i) (u i) y v (h i) g (p i) q

  stable : ∀ {a b c d} h → a ≤ h + b → h + h + b < c → c ≤ h + d → a < d
  stable {a} {b} {c} {e} h p q t =
    <-+-cancelˡ {k = h} {m = a} {n = e}
      (trans (s≤ (trans (≤-refl +≤ p) (by-eq (+-assoc h h b)))) (trans q t))

  module Pair (r : ℕ) (x y : V) (bound : Bound x r)
      (i₀ : Ix d) (t : T) (big : mag (x i₀) ≡ r)
      (good : measure y t ≡ r) (bad : measure y (revAxis t) ≡ 0) where
    b : Ix d → Bit
    b i = head (x i)
    w : Ix d → ℕ
    w i = mag (x i)
    f : T → ℕ
    f u = card (mul x y u)
    row : T → Ix d → ℕ
    row u i = f (B i (b i) u) · w i
    entry : T → Ix d → Ix d → ℕ
    entry u i j = measure y (A j (b j) (B i (b i) u)) · w j · w i

    expand : ∀ u → sum d (row u) ≡ sum d (λ i → sum d (entry u i))
    expand u = sum-cong d (row u) (λ i → sum d (entry u i)) λ i →
      sum-scale d (λ j → measure y (A j (b j) (B i (b i) u)) · w j) (w i)

    zero : ∀ i → entry (revAxis t) i i ≡ 0
    zero i = cong (λ k → k · w i · w i)
      (read-cong (measure y) (diagonal i (b i) (revAxis t)) ∙ bad)

    match : ∀ i j → entry (revAxis t) i j ≤ entry t j i
    match i j with skew j i (b j) (b i) t
    ... | inl rfl = trans (by-eq (zero i)) z≤
    ... | inr e = by-eq (sym (read-cong (λ u → measure y u · w i · w j) e ∙ reorder _ (w i) (w j)))

    surplus-at : r · r · r + entry (revAxis t) i₀ i₀ ≤ entry t i₀ i₀
    surplus-at = by-eq (cong (r · r · r +_) (zero i₀) ∙ +-zero _ ∙ sym
      (cong (λ a → a · w i₀ · w i₀) (read-cong (measure y) (diagonal i₀ (b i₀) t) ∙ good)
       ∙ cong (λ a → r · a · a) big))

    gap : r · r · r + sum d (row (revAxis t)) ≤ sum d (row t)
    gap = trans (by-eq (cong (r · r · r +_) (expand (revAxis t))))
      (trans (double-surplus d i₀ (r · r · r) (entry (revAxis t)) (entry t) match surplus-at)
        (by-eq (sym (expand t))))

    margin : ∀ {Z : SSet ℓ-zero} (h : N) → rank d · (card h · r) < r · r · r
      → (∀ u → card h + f (revAxis u) < f u → Z) → Z
    margin h wide yes = search d (λ i → mul x y (B i (b i) t))
      (λ i → h ⊕ mul x y (B i (b i) (revAxis t)))
      (λ i p → yes (B i (b i) t)
        (trans (s≤ (≤-refl +≤ by-eq (read-cong f (rev (opposite i (b i) t))))) p))
      (λ p → absurd (<-irrefl (trans (s≤ (trans gap
        (budget d (row t) (row (revAxis t)) (card h · r) (bound-row p)))) (wide +≤ ≤-refl))))
      where
      bound-row : (∀ i → f (B i (b i) t) ≤ card h + f (B i (b i) (revAxis t))) →
        ∀ i → row t i ≤ card h · r + row (revAxis t) i
      bound-row p i = trans (≤-·ʳ (p i)) (trans (by-eq (sym (·-distribʳ _ _ (w i))))
        ((≤-·ˡ (bound i)) +≤ ≤-refl))

    h₀ = rank d · (r + r)

    protected : ∀ u → h₀ + h₀ + f (revAxis u) < f u →
      ∀ x′ y′ → Bound y′ r
        → (∀ i → Near (x i) (x′ i) ×ᵇ Near (x′ i) (x i))
        → (∀ i → Near (y i) (y′ i) ×ᵇ Near (y′ i) (y i))
        → Bound x′ r → Bound y r → card (mul x′ y′ (revAxis u)) < card (mul x′ y′ u)
    protected u p x′ y′ a l c a′ w′ =
      stable {b = f (revAxis u)} {c = f u} {d = card (mul x′ y′ u)} h₀
        (delta r x′ y′ x y (revAxis u) a′ w′ (λ i → tail (l i)) (λ i → tail (c i))) p
        (delta r x y x′ y′ u bound a (λ i → head (l i)) (λ i → head (c i)))

width : ∀ d k → d · (2 · (d · 2)) < suc k →
  let r = suc k
      h = d · (r + r)
  in d · ((h + h) · r) < r · r · r
width d k p = trans (s≤ (by-eq e)) (<-·ʳ (<-·ʳ p))
  where
  twice : ∀ a → a + a ≡ 2 · a
  twice a = cong (a +_) (sym (+-zero a))
  r = suc k
  h = d · (r + r)
  e : d · ((h + h) · r) ≡ d · (2 · (d · 2)) · r · r
  e = ·-assoc d (h + h) r ∙ cong (_· r)
    (cong (d ·_) (twice h ∙ cong (2 ·_) (cong (d ·_) (twice r) ∙ ·-assoc d 2 r)
      ∙ ·-assoc 2 (d · 2) r) ∙ ·-assoc d (2 · (d · 2)) r)
