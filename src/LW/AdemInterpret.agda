{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemInterpret where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat
open import Cubical.Data.Sigma
open import Cubical.Data.Bool using (Bool ; false ; true ; _⊕_)
open import Cubical.Data.Vec using (Vec ; [] ; _∷_ ; zipWith ; replicate)
open import Cubical.Algebra.AbGroup.Base using (move4)
open import Cubical.HITs.SetTruncation as ST
open import Cubical.Cohomology.EilenbergMacLane.Base using
  (_+ₕ_ ; 0ₕ ; rUnitₕ ; lUnitₕ ; assocₕ ; commₕ)
open import LW.CohBase
open import LW.CohFinite
open import LW.CohKunneth
open import LW.AdemAlgebra
open import LW.AdemHorner
open import LW.AdemRows using (doubleH)
open import LW.AdemFinite

private
  variable
    ℓ : Level
    W : Type ℓ

sumBits : (n : ℕ) {k : ℕ} → Vec (H n W) k → Vec Bool k → H n W
sumBits n [] [] = 0ₕ n
sumBits n (a ∷ as) (false ∷ bs) = sumBits n as bs
sumBits n (a ∷ as) (true ∷ bs) = a +ₕ sumBits n as bs

opaque
  sumBits-zero : (n : ℕ) {k : ℕ} (as : Vec (H n W) k)
    → sumBits n as (replicate false) ≡ 0ₕ n
  sumBits-zero n [] = refl
  sumBits-zero n (a ∷ as) = sumBits-zero n as

  sumBits-add : (n : ℕ) {k : ℕ} (as : Vec (H n W) k) (p q : Vec Bool k)
    → sumBits n as (zipWith _⊕_ p q) ≡ sumBits n as p +ₕ sumBits n as q
  sumBits-add n [] [] [] = sym (rUnitₕ n (0ₕ n))
  sumBits-add n (a ∷ as) (false ∷ p) (false ∷ q) = sumBits-add n as p q
  sumBits-add n (a ∷ as) (true ∷ p) (false ∷ q) =
    cong (a +ₕ_) (sumBits-add n as p q)
    ∙ assocₕ n a (sumBits n as p) (sumBits n as q)
  sumBits-add n (a ∷ as) (false ∷ p) (true ∷ q) =
    cong (a +ₕ_) (sumBits-add n as p q)
    ∙ assocₕ n a (sumBits n as p) (sumBits n as q)
    ∙ cong (_+ₕ sumBits n as q) (commₕ n a (sumBits n as p))
    ∙ sym (assocₕ n (sumBits n as p) a (sumBits n as q))
  sumBits-add n (a ∷ as) (true ∷ p) (true ∷ q) = sumBits-add n as p q
    ∙ sym (move4 a (sumBits n as p) a (sumBits n as q) _+ₕ_ (assocₕ n) (commₕ n)
      ∙ cong (_+ₕ (sumBits n as p +ₕ sumBits n as q)) (doubleH n a)
      ∙ lUnitₕ n (sumBits n as p +ₕ sumBits n as q))

Triangle : (n : ℕ) (W : Type ℓ) → Type ℓ
Triangle n W = (λ d → Coeffsˣ d W) ˣ n

TriangleIso : (n : ℕ) (W : Type ℓ)
  → Iso (H n (RP × (RP × W))) (Triangle n W)
TriangleIso n W = compIso (Kunnethˣ n (RP × W)) (mapˣIso (λ d → Kunnethˣ d W) n)

module Interpretation {ℓ : Level} {W : Type ℓ} (cs : (n : ℕ) → Vec (H n W) 7) where
  axisClasses : (n : ℕ) → axis n → Coeffsˣ n W
  axisClasses zero b = sumBits zero (cs zero) b
  axisClasses (suc n) (c , b) = axisClasses n c , sumBits (suc n) (cs (suc n)) b

  triangleClasses : (n : ℕ) → triangle n → Triangle n W
  triangleClasses zero b = sumBits zero (cs zero) b
  triangleClasses (suc n) (c , a) = triangleClasses n c , axisClasses (suc n) a

  axisValue : (n : ℕ) → axis n → H n (RP × W)
  axisValue n a = eval {W = W} n (axisClasses n a)

  triangleValue : (n : ℕ) → triangle n → H n (RP × (RP × W))
  triangleValue n c = eval {W = RP × W} n (mapˣ (λ d → eval {W = W} d) n (triangleClasses n c))

  vH : H 1 (RP × (RP × W))
  vH = pullH 1 snd uH

  opaque
    axis-zero : (n : ℕ) → axisValue n (zeroAxis n) ≡ 0ₕ n
    axis-zero zero = cong (pullH zero snd) (sumBits-zero zero (cs zero))
    axis-zero (suc n) =
      cong₂ _+ₕ_ (cong (raise n uH) (axis-zero n))
        (cong (pullH (suc n) snd) (sumBits-zero (suc n) (cs (suc n))))
      ∙ cong (_+ₕ 0ₕ (suc n)) (raise-zero n uH)
      ∙ rUnitₕ (suc n) (0ₕ (suc n))

    triangle-zero : (n : ℕ) → triangleValue n (zeroTriangle n) ≡ 0ₕ n
    triangle-zero zero = cong (pullH zero snd) (axis-zero zero)
    triangle-zero (suc n) =
      cong₂ _+ₕ_ (cong (raise n uH) (triangle-zero n))
        (cong (pullH (suc n) snd) (axis-zero (suc n)))
      ∙ cong (_+ₕ 0ₕ (suc n)) (raise-zero n uH)
      ∙ rUnitₕ (suc n) (0ₕ (suc n))

    axis-constant : (n : ℕ) (b : Bits)
      → axisValue n (constantAxis n b) ≡ pullH n snd (sumBits n (cs n) b)
    axis-constant zero b = refl
    axis-constant (suc n) b =
      cong (λ z → raise n uH z +ₕ pullH (suc n) snd (sumBits (suc n) (cs (suc n)) b))
        (axis-zero n)
      ∙ cong (_+ₕ pullH (suc n) snd (sumBits (suc n) (cs (suc n)) b)) (raise-zero n uH)
      ∙ lUnitₕ (suc n) _

    triangle-constant : (n : ℕ) (b : Bits)
      → triangleValue n (constantTriangle n b)
        ≡ pullH n (λ z → snd (snd z)) (sumBits n (cs n) b)
    triangle-constant zero b = pull-compose zero snd snd (sumBits zero (cs zero) b)
    triangle-constant (suc n) b =
      cong₂ _+ₕ_ (cong (raise n uH) (triangle-zero n))
        (cong (pullH (suc n) snd) (axis-constant (suc n) b))
      ∙ cong (_+ₕ pullH (suc n) snd (pullH (suc n) snd (sumBits (suc n) (cs (suc n)) b)))
          (raise-zero n uH)
      ∙ lUnitₕ (suc n) _
      ∙ pull-compose (suc n) snd snd (sumBits (suc n) (cs (suc n)) b)

    axis-add : (n : ℕ) (a b : axis n)
      → axisValue n (plusAxis n a b) ≡ axisValue n a +ₕ axisValue n b
    axis-add zero a b = cong (pullH zero snd) (sumBits-add zero (cs zero) a b)
      ∙ pull-add zero snd (sumBits zero (cs zero) a) (sumBits zero (cs zero) b)
    axis-add (suc n) (a , x) (b , y) =
      cong₂ _+ₕ_
        (cong (raise n uH) (axis-add n a b)
          ∙ raise-add n uH (axisValue n a) (axisValue n b))
        (cong (pullH (suc n) snd) (sumBits-add (suc n) (cs (suc n)) x y)
          ∙ pull-add (suc n) snd (sumBits (suc n) (cs (suc n)) x) (sumBits (suc n) (cs (suc n)) y))
      ∙ move4 (raise n uH (axisValue n a)) (raise n uH (axisValue n b))
          (pullH (suc n) snd (sumBits (suc n) (cs (suc n)) x))
          (pullH (suc n) snd (sumBits (suc n) (cs (suc n)) y))
          _+ₕ_ (assocₕ (suc n)) (commₕ (suc n))

    triangle-add : (n : ℕ) (a b : triangle n)
      → triangleValue n (plusTriangle n a b) ≡ triangleValue n a +ₕ triangleValue n b
    triangle-add zero a b = cong (pullH zero snd) (axis-add zero a b)
      ∙ pull-add zero snd (axisValue zero a) (axisValue zero b)
    triangle-add (suc n) (a , x) (b , y) =
      cong₂ _+ₕ_
        (cong (raise n uH) (triangle-add n a b)
          ∙ raise-add n uH (triangleValue n a) (triangleValue n b))
        (cong (pullH (suc n) snd) (axis-add (suc n) x y)
          ∙ pull-add (suc n) snd (axisValue (suc n) x) (axisValue (suc n) y))
      ∙ move4 (raise n uH (triangleValue n a)) (raise n uH (triangleValue n b))
          (pullH (suc n) snd (axisValue (suc n) x))
          (pullH (suc n) snd (axisValue (suc n) y))
          _+ₕ_ (assocₕ (suc n)) (commₕ (suc n))

    axis-shift : (n : ℕ) (a : axis n)
      → axisValue (suc n) (a , zeroBits) ≡ raise n uH (axisValue n a)
    axis-shift n a =
      cong (raise n uH (axisValue n a) +ₕ_)
        (cong (pullH (suc n) snd) (sumBits-zero (suc n) (cs (suc n))))
      ∙ rUnitₕ (suc n) _

    triangle-U : (n : ℕ) (c : triangle n)
      → triangleValue (suc n) (shiftU n c) ≡ raise n uH (triangleValue n c)
    triangle-U n c = cong (raise n uH (triangleValue n c) +ₕ_)
      (cong (pullH (suc n) snd) (axis-zero (suc n))) ∙ rUnitₕ (suc n) _

    triangle-V : (n : ℕ) (c : triangle n)
      → triangleValue (suc n) (shiftV n c) ≡ raise n vH (triangleValue n c)
    triangle-V zero c =
      cong₂ _+ₕ_ (cong (raise zero uH) (triangle-zero zero))
        (cong (pullH 1 snd) (axis-shift zero c))
      ∙ cong (_+ₕ pullH 1 snd (raise zero uH (axisValue zero c))) (raise-zero zero uH)
      ∙ lUnitₕ 1 _
      ∙ pull-raise zero snd uH (axisValue zero c)
    triangle-V (suc n) (c , a) =
      cong₂ _+ₕ_ (cong (raise (suc n) uH) (triangle-V n c))
        (cong (pullH (suc (suc n)) snd) (axis-shift (suc n) a)
          ∙ pull-raise (suc n) snd uH (axisValue (suc n) a))
      ∙ cong (_+ₕ raise (suc n) vH (pullH (suc n) snd (axisValue (suc n) a)))
          (raise-comm n uH vH (triangleValue n c))
      ∙ sym (raise-add (suc n) vH (raise n uH (triangleValue n c))
          (pullH (suc n) snd (axisValue (suc n) a)))

  interpret : {n : ℕ} → Polynomial n → H n (RP × (RP × W))
  interpret {n} (constant b) = pullH n (λ z → snd (snd z)) (sumBits n (cs n) b)
  interpret (p ⊞ q) = interpret p +ₕ interpret q
  interpret (U {n} p) = raise n uH (interpret p)
  interpret (V {n} p) = raise n vH (interpret p)

  opaque
    normalization-sound : {n : ℕ} (p : Polynomial n) → interpret p ≡ triangleValue n (normal p)
    normalization-sound {n} (constant b) = sym (triangle-constant n b)
    normalization-sound {n} (p ⊞ q) = cong₂ _+ₕ_ (normalization-sound p) (normalization-sound q)
      ∙ sym (triangle-add n (normal p) (normal q))
    normalization-sound (U {n} p) = cong (raise n uH) (normalization-sound p)
      ∙ sym (triangle-U n (normal p))
    normalization-sound (V {n} p) = cong (raise n vH) (normalization-sound p)
      ∙ sym (triangle-V n (normal p))

  opaque
    map-eval-inverse : (n : ℕ) (c : Triangle n W)
      → mapˣ (λ d → eval {W = W} d) n c ≡ Iso.inv (mapˣIso (λ d → Kunnethˣ d W) n) c
    map-eval-inverse zero c = eval-inverse {W = W} zero c
    map-eval-inverse (suc n) (c , a) = cong₂ _,_ (map-eval-inverse n c) (eval-inverse {W = W} (suc n) a)

    triangle-inverse : (n : ℕ) (c : triangle n)
      → triangleValue n c ≡ Iso.inv (TriangleIso n W) (triangleClasses n c)
    triangle-inverse n c = eval-inverse {W = RP × W} n (mapˣ (λ d → eval {W = W} d) n (triangleClasses n c))
      ∙ cong (Iso.inv (Kunnethˣ n (RP × W))) (map-eval-inverse n (triangleClasses n c))

    triangle-unique : (n : ℕ) (c d : triangle n)
      → triangleValue n c ≡ triangleValue n d → triangleClasses n c ≡ triangleClasses n d
    triangle-unique n c d p = isoInvInjective (TriangleIso n W)
      (triangleClasses n c) (triangleClasses n d)
      (sym (triangle-inverse n c) ∙ p ∙ triangle-inverse n d)

  outerClass : (d a : ℕ) → Triangle (a + d) W → Coeffsˣ d W
  outerClass d (suc a) c = outerClass d a (fst c)
  outerClass zero zero c = c
  outerClass (suc d) zero c = snd c

  innerClass : (d b : ℕ) → Coeffsˣ (b + d) W → H d W
  innerClass d (suc b) c = innerClass d b (fst c)
  innerClass zero zero c = c
  innerClass (suc d) zero c = snd c

  opaque
    outer-map : (d a : ℕ) (c : triangle (a + d))
      → outerClass d a (triangleClasses (a + d) c) ≡ axisClasses d (outer d a c)
    outer-map zero zero c = refl
    outer-map (suc d) zero c = refl
    outer-map d (suc a) (c , t) = outer-map d a c

    inner-map : (d b : ℕ) (c : axis (b + d))
      → innerClass d b (axisClasses (b + d) c) ≡ sumBits d (cs d) (inner d b c)
    inner-map zero zero c = refl
    inner-map (suc d) zero c = refl
    inner-map d (suc b) (c , t) = inner-map d b c

    selector-map : (d a b : ℕ) (c : triangle (a + (b + d)))
      → innerClass d b (outerClass (b + d) a (triangleClasses (a + (b + d)) c))
        ≡ sumBits d (cs d) (inner d b (outer (b + d) a c))
    selector-map d a b c = cong (innerClass d b) (outer-map (b + d) a c)
      ∙ inner-map d b (outer (b + d) a c)

  opaque
    normal-coefficients-zero : {n : ℕ} (p : Polynomial n) → interpret p ≡ 0ₕ n
      → triangleClasses n (normal p) ≡ triangleClasses n (zeroTriangle n)
    normal-coefficients-zero {n} p z = triangle-unique n (normal p) (zeroTriangle n)
      (sym (normalization-sound p) ∙ z ∙ sym (triangle-zero n))

    outer-zero : (d a : ℕ) → outer d a (zeroTriangle (a + d)) ≡ zeroAxis d
    outer-zero d (suc a) = outer-zero d a
    outer-zero zero zero = refl
    outer-zero (suc d) zero = refl

    inner-zero : (d b : ℕ) → inner d b (zeroAxis (b + d)) ≡ zeroBits
    inner-zero d (suc b) = inner-zero d b
    inner-zero zero zero = refl
    inner-zero (suc d) zero = refl

  opaque
    coefficient-zero : (d a b : ℕ) (p : Polynomial (a + (b + d)))
      → interpret p ≡ 0ₕ (a + (b + d))
      → sumBits d (cs d) (inner d b (outer (b + d) a (normal p))) ≡ 0ₕ d
    coefficient-zero d a b p z =
      sym (selector-map d a b (normal p))
      ∙ cong (λ c → innerClass d b (outerClass (b + d) a c)) (normal-coefficients-zero p z)
      ∙ selector-map d a b (zeroTriangle (a + (b + d)))
      ∙ cong (sumBits d (cs d))
          (cong (inner d b) (outer-zero (b + d) a) ∙ inner-zero d b)
      ∙ sumBits-zero d (cs d)

  opaque
    comparison-row-1 : interpret (BM ⊞ swap BM) ≡ 0ₕ 24
      → sumBits 11 (cs 11) (plusBits b₀ b₅) ≡ 0ₕ 11
    comparison-row-1 p = cong (sumBits 11 (cs 11)) (sym comparison-1-12)
      ∙ coefficient-zero 11 1 12 (BM ⊞ swap BM) p

    comparison-row-2 : interpret (BM ⊞ swap BM) ≡ 0ₕ 24
      → sumBits 11 (cs 11) (plusBits b₄ b₅) ≡ 0ₕ 11
    comparison-row-2 p = cong (sumBits 11 (cs 11)) (sym comparison-2-11)
      ∙ coefficient-zero 11 2 11 (BM ⊞ swap BM) p

    comparison-row-3 : interpret (BM ⊞ swap BM) ≡ 0ₕ 24
      → sumBits 11 (cs 11) (plusBits (plusBits b₀ b₁) b₃) ≡ 0ₕ 11
    comparison-row-3 p = cong (sumBits 11 (cs 11)) (sym comparison-3-10)
      ∙ coefficient-zero 11 3 10 (BM ⊞ swap BM) p
