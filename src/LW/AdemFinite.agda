{-# OPTIONS --safe #-}
module LW.AdemFinite where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool ; false ; true ; _⊕_)
open import Cubical.Data.Vec using (Vec ; [] ; _∷_ ; zipWith ; replicate)

-- Seven coefficient slots, one for each possible inner square i=0,...,6.
-- At residual degree d, slot i means Sq^(d-6-i) Sq^i x (or zero when
-- outside the allowed range). Degree remains part of the syntax below.
Bits : Type
Bits = Vec Bool 7

zeroBits : Bits
zeroBits = replicate false

plusBits : Bits → Bits → Bits
plusBits = zipWith _⊕_

axis : ℕ → Type
axis zero = Bits
axis (suc n) = axis n × Bits

zeroAxis : (n : ℕ) → axis n
zeroAxis zero = zeroBits
zeroAxis (suc n) = zeroAxis n , zeroBits

plusAxis : (n : ℕ) → axis n → axis n → axis n
plusAxis zero = plusBits
plusAxis (suc n) (a , x) (b , y) = plusAxis n a b , plusBits x y

-- Outer coefficient degree d contains a full inner vector through degree d.
triangle : ℕ → Type
triangle zero = Bits
triangle (suc n) = triangle n × axis (suc n)

zeroTriangle : (n : ℕ) → triangle n
zeroTriangle zero = zeroBits
zeroTriangle (suc n) = zeroTriangle n , zeroAxis (suc n)

plusTriangle : (n : ℕ) → triangle n → triangle n → triangle n
plusTriangle zero = plusBits
plusTriangle (suc n) (a , x) (b , y) = plusTriangle n a b , plusAxis (suc n) x y

constantAxis : (n : ℕ) → Bits → axis n
constantAxis zero b = b
constantAxis (suc n) b = zeroAxis n , b

constantTriangle : (n : ℕ) → Bits → triangle n
constantTriangle zero b = b
constantTriangle (suc n) b = zeroTriangle n , constantAxis (suc n) b

shiftU : (n : ℕ) → triangle n → triangle (suc n)
shiftU n c = c , zeroAxis (suc n)

shiftV : (n : ℕ) → triangle n → triangle (suc n)
shiftV zero c = zeroBits , (c , zeroBits)
shiftV (suc n) (c , a) = shiftV n c , (a , zeroBits)

infixl 6 _⊞_
data Polynomial : ℕ → Type where
  constant : {n : ℕ} → Bits → Polynomial n
  _⊞_ : {n : ℕ} → Polynomial n → Polynomial n → Polynomial n
  U V : {n : ℕ} → Polynomial n → Polynomial (suc n)

normal : {n : ℕ} → Polynomial n → triangle n
normal {n} (constant b) = constantTriangle n b
normal {n} (p ⊞ q) = plusTriangle n (normal p) (normal q)
normal (U {n} p) = shiftU n (normal p)
normal (V {n} p) = shiftV n (normal p)

swap : {n : ℕ} → Polynomial n → Polynomial n
swap (constant b) = constant b
swap (p ⊞ q) = swap p ⊞ swap q
swap (U p) = V (swap p)
swap (V p) = U (swap p)

-- Multiplication by T_X(v)=uv+v², expressed using only linear shifts.
tv : {n : ℕ} → Polynomial n → Polynomial (suc (suc n))
tv p = U (V p) ⊞ V (V p)

b₀ b₁ b₂ b₃ b₄ b₅ b₆ : Bits
b₀ = true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []
b₁ = false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ false ∷ []
b₂ = false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ false ∷ []
b₃ = false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ false ∷ []
b₄ = false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ false ∷ []
b₅ = false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ false ∷ []
b₆ = false ∷ false ∷ false ∷ false ∷ false ∷ false ∷ true ∷ []

-- Σ_{j=0}^n U^(n-j) c_(n+j), in Horner form. Every c_(n+j)
-- has the same inner-square slot but a different residual degree.
squarePolynomial : (n k : ℕ) → Bits → Polynomial (k + n)
squarePolynomial n zero b = constant b
squarePolynomial n (suc k) b = U (squarePolynomial n k b) ⊞ constant b

E₀ : Polynomial 12
E₀ = squarePolynomial 6 6 b₀
E₁ : Polynomial 14
E₁ = squarePolynomial 7 7 b₁
E₂ : Polynomial 16
E₂ = squarePolynomial 8 8 b₂
E₃ : Polynomial 18
E₃ = squarePolynomial 9 9 b₃
E₄ : Polynomial 20
E₄ = squarePolynomial 10 10 b₄
E₅ : Polynomial 22
E₅ = squarePolynomial 11 11 b₅
E₆ : Polynomial 24
E₆ = squarePolynomial 12 12 b₆

BM : Polynomial 24
BM = tv (tv (tv (tv (tv (tv E₀ ⊞ E₁) ⊞ E₂) ⊞ E₃) ⊞ E₄) ⊞ E₅) ⊞ E₆

-- These three selectors pick u^1 v^12, u^2 v^11 and u^3 v^10.
outer : (d a : ℕ) → triangle (a + d) → axis d
outer d (suc a) c = outer d a (fst c)
outer zero zero c = c
outer (suc d) zero c = snd c

inner : (d b : ℕ) → axis (b + d) → Bits
inner d (suc b) c = inner d b (fst c)
inner zero zero c = c
inner (suc d) zero c = snd c

comparison : triangle 24
comparison = normal (BM ⊞ swap BM)

comparison-1-12 : inner 11 12 (outer 23 1 comparison) ≡ plusBits b₀ b₅
comparison-1-12 = refl

comparison-2-11 : inner 11 11 (outer 22 2 comparison) ≡ plusBits b₄ b₅
comparison-2-11 = refl

comparison-3-10 : inner 11 10 (outer 21 3 comparison) ≡ plusBits (plusBits b₀ b₁) b₃
comparison-3-10 = refl
