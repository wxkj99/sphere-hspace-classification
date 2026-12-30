{-# OPTIONS --safe --cubical --guardedness --no-import-sorts --lossy-unification #-}
module Sphere.Lattice.Sum where

open import Sphere.Lattice.Natural public

private variable n : Dim
-- Accumulate positive and negative contributions separately in each row.
infixr 6 _*_
flip : Bit → Bit
flip plus = minus
flip minus = plus

_*_ : Bit → Bit → Bit
plus * b = b
minus * b = flip b

Scalar = Bit ×ᵇ N
Vector : Dim → SSet ℓ-zero
Vector n = Ix n → Scalar
infixr 5 _∷_
_∷_ : Scalar → Vector n → Vector (sucD n)
(x ∷ xs) first = x
(x ∷ xs) (next i) = xs i

blank : ∀ n → Vector n
blank zeroD ()
blank (sucD n) = (plus ,ᵇ z) ∷ blank n

Axis : Dim → SSet ℓ-zero
Axis n = Bit ×ᵇ Ix n

revAxis : Axis n → Axis n
revAxis t = flip (head t) ,ᵇ tail t

slot : Bit → N → N
slot b z = z
slot plus (s k) = s k
slot minus (s k) = z

read : Vector n → Axis n → N
read y (b ,ᵇ i) = slot (b * head (y i)) (tail (y i))

mag : Scalar → ℕ
mag x = card (tail x)

measure : Vector n → Axis n → ℕ
measure y t = card (read y t)

Bound : Vector n → ℕ → SSet ℓ-zero
Bound {n} y r = (i : Ix n) → mag (y i) ≤ r

data Near (x y : Scalar) : SSet ℓ-zero where
  small : mag x ≤ 1 → Near x y
  same-sign : head x ≐ head y → mag x ≤ suc (mag y) → Near x y

near : ∀ {x y} → x ≐ y → Near x y
near rfl = same-sign rfl (≤-suc ≤-refl)

private
  slot≤ : ∀ b a → card (slot b a) ≤ card a
  slot≤ b z = z≤
  slot≤ plus (s n) = ≤-refl
  slot≤ minus (s n) = z≤

  slot-step : ∀ t a b → card a ≤ suc (card b) → card (slot t a) ≤ suc (card (slot t b))
  slot-step t z b p = z≤
  slot-step plus (s a) z p = p
  slot-step plus (s a) (s b) p = p
  slot-step minus (s a) b p = z≤

  read-step : ∀ (y v : Vector n) t → Near (y (tail t)) (v (tail t))
    → measure y t ≤ suc (measure v t)
  read-step y v t (small p) = trans (slot≤ _ _) (trans p (s≤ z≤))
  read-step y v t (same-sign q p) =
    trans (slot-step _ _ _ p)
      (s≤ (by-eq (read-cong (λ b → card (slot (head t * b) (tail (v (tail t))))) q)))

  move : ∀ r (f : Bit → ℕ) (x u : Scalar) → (∀ b → f b ≤ r) → Near x u
    → f (head x) · mag x ≤ r + f (head u) · mag u
  move r f x u h (small p) = trans (h (head x) ·≤ p) (trans (by-eq (·-identityʳ r)) ≤SumLeft)
  move r f x u h (same-sign e p) =
    trans (≤-·ˡ p) (trans (by-eq (·-suc _ _)) (h (head x) +≤ by-eq (read-cong (λ b → f b · mag u) e)))

row-step : ∀ r (a : Bit → Axis n) x u (y v : Vector n)
  → mag x ≤ r → Bound v r → Near x u → (∀ i → Near (y i) (v i))
  → measure y (a (head x)) · mag x ≤ r + r + measure v (a (head u)) · mag u
row-step r a x u y v h g p q = trans (≤-·ʳ (read-step y v (a (head x)) (q (tail (a (head x))))))
  (trans (h +≤ move r (λ b → measure v (a b)) x u (λ b → trans (slot≤ _ _) (g (tail (a b)))) p)
    (by-eq (+-assoc r r _)))
