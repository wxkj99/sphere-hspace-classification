{-# OPTIONS --safe #-}
module Hopf.F2Expressions where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_)
open import Cubical.Data.Vec using (Vec; []; _∷_; lookup; head; tail)
open import Cubical.Data.FinData.Base using (Fin) renaming (zero to fz; suc to fs)
open import Hopf.BarSplittingLinear using (Space)

-- A small proof-producing normalizer for additions in characteristic two.
-- Its only atoms are the supplied coordinates; no equality test on C is used.
data Expr (n : ℕ) : Type where
  nil : Expr n
  var : Fin n → Expr n
  _⊕e_ : Expr n → Expr n → Expr n
infixr 6 _⊕e_

zeroMask : ∀ n → Vec Bool n
zeroMask zero = []
zeroMask (suc n) = false ∷ zeroMask n

oneMask : ∀ {n} → Fin n → Vec Bool n
oneMask {suc n} fz = true ∷ zeroMask n
oneMask (fs i) = false ∷ oneMask i

xorMask : ∀ {n} → Vec Bool n → Vec Bool n → Vec Bool n
xorMask {zero} as bs = []
xorMask {suc n} as bs = (head as ⊕ head bs) ∷ xorMask (tail as) (tail bs)

normal : ∀ {n} → Expr n → Vec Bool n
normal {n} nil = zeroMask n
normal (var i) = oneMask i
normal (e ⊕e f) = xorMask (normal e) (normal f)

module Solve (V : Space) where
  open Space V
  dot : ∀ {n} → Vec C n → Vec Bool n → C
  dot {zero} xs bs = z
  dot {suc n} xs bs = select (head bs) (head xs) (dot (tail xs) (tail bs))

  get : ∀ {n} → Fin n → Vec C n → C
  get fz xs = head xs
  get (fs i) xs = get i (tail xs)

  value : ∀ {n} → Vec C n → Expr n → C
  value xs nil = z
  value xs (var i) = get i xs
  value xs (e ⊕e f) = value xs e ⊞ value xs f

  private
    dot-zero : ∀ {n} (xs : Vec C n) → dot xs (zeroMask n) ≡ z
    dot-zero [] = refl
    dot-zero (_ ∷ xs) = dot-zero xs
    dot-one : ∀ {n} (i : Fin n) (xs : Vec C n) → dot xs (oneMask i) ≡ get i xs
    dot-one fz xs = cong (head xs ⊞_) (dot-zero (tail xs)) ∙ runit (head xs)
    dot-one (fs i) xs = dot-one i (tail xs)
    bit : ∀ a b → xor a b ≡ a ⊕ b
    bit false b = refl
    bit true false = refl
    bit true true = refl
    dot-xor : ∀ {n} (xs : Vec C n) (as bs : Vec Bool n)
      → dot xs (xorMask as bs) ≡ dot xs as ⊞ dot xs bs
    dot-xor {zero} xs as bs = sym (unit z)
    dot-xor {suc n} xs as bs = cong₂ (λ c y → select c (head xs) y) (sym (bit (head as) (head bs))) (dot-xor (tail xs) (tail as) (tail bs))
      ∙ linear-bit (head as) (head bs) (head xs) (dot (tail xs) (tail as)) (dot (tail xs) (tail bs))

  sound : ∀ {n} (xs : Vec C n) (e : Expr n) → dot xs (normal e) ≡ value xs e
  sound xs nil = dot-zero xs
  sound xs (var i) = dot-one i xs
  sound xs (e ⊕e f) = dot-xor xs (normal e) (normal f) ∙ cong₂ _⊞_ (sound xs e) (sound xs f)

  solve : ∀ {n} (xs : Vec C n) (e f : Expr n) → normal e ≡ normal f → value xs e ≡ value xs f
  solve xs e f p = sym (sound xs e) ∙ cong (dot xs) p ∙ sound xs f
