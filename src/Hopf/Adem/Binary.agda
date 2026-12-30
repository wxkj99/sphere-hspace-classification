{-# OPTIONS --safe #-}
module Hopf.Adem.Binary where

-- For Sqᵃ Sqᵇ, drop (2,1) u times to read the coefficient of Sq^(a+b−u) Sqᵘ.
-- The convention head a 0 = true also handles admissible pairs.
open import Basics
open import Hopf.Adem.Parity using (choose₂; choose-even-odd; choose-odd-even; split-parity)
  renaming (choose-even to even; choose-odd to odd)

head : ℕ → ℕ → Bool
head a zero = true
head a (suc b) = choose₂ b a

drop : (ℕ → ℕ → Bool) → ℕ → ℕ → ℕ → Bool
drop f a b zero = f a b
drop f zero b (suc t) = false
drop f 1 b (suc t) = false
drop f (suc (suc a)) zero (suc t) = false
drop f (suc (suc a)) (suc b) (suc t) = drop f a b t

norm : ℕ → ℕ → ℕ → Bool
norm = drop head

-- Four adjacent coefficients and the three boundary terms needed when halving.
record Window : Type where
  constructor box
  field
    base left right both : Bool
    pascal inner edge : Bool

private
  before : ℕ → ℕ → Bool
  before 0 b = false
  before (suc a) b = head a b

  inside : ℕ → ℕ → Bool
  inside a 0 = false
  inside a (suc b) = before a (suc b)

window : ℕ → ℕ → ℕ → Window
window a b u = box (norm a b u) (norm (suc a) b u)
  (norm a (suc b) u) (norm (suc a) (suc b) u)
  (drop (λ i j → choose₂ j i) a b u) (drop inside a b u) (drop before a b u)

open Window

halve : Bool → Window → Window
halve false w = box (base w) (base w) (pascal w) false (pascal w) (inner w) (edge w)
halve true w = box (inner w) false (edge w) (edge w) (inner w) false false

private
  Step : ℕ → ℕ → ℕ → Type
  Step a b u = (window (doubleℕ a) (doubleℕ b) (doubleℕ u) ≡ halve false (window a b u))
    × (window (doubleℕ a) (doubleℕ b) (suc (doubleℕ u)) ≡ halve true (window a b u))

  step : ∀ a b u → Step a b u
  step 0 0 zero = refl , refl
  step (suc a) 0 zero = refl , refl
  step 0 (suc b) zero =
    (λ i → box true (odd b 0 i) true (choose-even-odd (suc b) 0 i) true false false) , refl
  step (suc a) (suc b) zero =
    (λ i → box (choose-odd-even b (suc a) i) (odd b (suc a) i)
      (even (suc b) (suc a) i) (choose-even-odd (suc b) (suc a) i)
      (even (suc b) (suc a) i) (odd b a i) (odd b a i)) ,
    (λ i → box (even b a i) (choose-even-odd b a i) (choose-odd-even b a i) (odd b a i)
      (choose-odd-even b a i) (cut a i) (cut a i))
    where
    cut : ∀ n → before (doubleℕ n) (suc (doubleℕ b)) ≡ false
    cut zero = refl
    cut (suc n) = choose-even-odd b n

  -- Two drops remove (4,2), so one recursive call handles all seven entries.
  step 0 b (suc u) = refl , refl
  step 1 0 (suc u) = refl , refl
  step 1 (suc b) (suc u) = refl , refl
  step (suc (suc a)) 0 (suc u) = refl , refl
  step (suc (suc a)) (suc b) (suc u) = step a b u

scale : ℕ → ℕ → ℕ
scale zero a = a
scale (suc k) a = doubleℕ (scale k a)

Frame = ℕ → ℕ → Window

frame : ℕ → ℕ → Frame
frame k t a b = window (scale k a) (scale k b) t

shift : Bool → Frame → Frame
shift i w a b = halve i (w a b)

opaque
  reduce : ∀ k t → Σ[ i ∈ Bool ] Σ[ u ∈ ℕ ] (frame (suc k) t ≡ shift i (frame k u))
  reduce k t with split-parity t
  ... | u , inl p = false , u , cong (frame (suc k)) p
    ∙ funExt λ a → funExt λ b → step (scale k a) (scale k b) u .fst
  ... | u , inr p = true , u , cong (frame (suc k)) p
    ∙ funExt λ a → funExt λ b → step (scale k a) (scale k b) u .snd
