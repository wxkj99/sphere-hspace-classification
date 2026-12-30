{-# OPTIONS --safe #-}
module Hopf.Adem.Relation where

open import Basics
open import LW.CohBase using (H)
open import Hopf.Dimensions using (double-as-sum)
open import Hopf.Squares using (componentH; entry-zero)
import LW.Coefficients as Sq
open import Hopf.ModTwo using (module Linear)
open import Hopf.Adem.Scalar using (Residue; residue; probe; left-coefficient; right-hit; right-miss)
open import Hopf.Adem.Diagonal using (module Sum)
open import Hopf.Adem.Binary using (norm)
import Hopf.Adem.Coefficient as Column

module Words {X : Type} (m D : ℕ) (x : H m X) where
  pair : ℕ → H D X
  pair i = componentH (i + m) D (componentH m (i + m) x)

module Degree {X : Type} (m d : ℕ) (x : H m X) where
  private D = d + m
  open Linear {X} D public using (V; z; _⊞_; scale; sum; sum-path; expand)
  open Words m D x public renaming (pair to q)

  inner : ∀ i → H (i + m) X
  inner i = componentH m (i + m) x

  grade : ∀ i j → j + i ≡ d → j + (i + m) ≡ D
  grade i j e = +-assoc j i m ∙ cong (_+ m) e

  too-late : ∀ i → d < i → q i ≡ z
  too-late i h = Sq.vanish (i + m) D (<-+ʳ h) (inner i)

  unstable : ∀ i → m < i → q i ≡ z
  unstable i h = cong (componentH (i + m) D)
    (Sq.above m (i + m) (<-asym (subst (_< i + m) (sym (+'≡+ m m)) (<-+ʳ h))) x)
    ∙ entry-zero (i + m) D

  absent : ∀ i → (∀ j → j ≤ i + m → ¬ (j + i ≡ d)) → q i ≡ z
  absent i miss with splitℕ-≤ i d
  ... | inr h = too-late i h
  ... | inl (j , e) = Sq.above (i + m) D
    (λ le → miss j (≤-+-cancelʳ {k = i + m}
      (subst2 _≤_ (sym (grade i j e)) (+'≡+ (i + m) (i + m)) le)) e) (inner i)

module Relation {X : Type} (m a b : ℕ) (x : H m X) where
  d = a + b
  D = d + m
  open Degree m d x
  open Sum {X} D
  module Side (p e : ℕ → ℕ) where
    term : Residue → ℕ → V
    term f i = scale (probe f (p i) (e i)) (q i)
    row : Residue → V
    row f = sum d (term f)

  module L = Side (λ i → i + i) (d ∸_)
  module R = Side (d ∸_) (λ i → i + i)
  f = residue a b
  Comparison = L.row f ≡ R.row f

  private
    isolate : (t : ℕ → V) → (∀ i → i ≤ d → ¬ (i ≡ b) → t i ≡ z)
      → t b ≡ q b → sum d t ≡ q b
    isolate t miss hit = sum-path d same ∙ pick a d (q b) d
      (λ absent → Empty.rec (absent b ≤SumRight (+-comm b a)))
      where
      same : ∀ i → i ≤ d → t i ≡ marker a d (q b) i
      same i le with discreteℕ (i + a) d
      ... | yes e = cong t (inj-+m (e ∙ +-comm a b)) ∙ hit
      ... | no ne = miss i le (λ p → ne (cong (_+ a) p ∙ +-comm b a))

    right : R.row f ≡ q b
    right = isolate (R.term f)
      (λ i p ne → cong (λ u → scale u (q i)) (right-miss a b (d ∸ i) i (≤-∸-+-cancel p) ne))
      (cong (λ u → scale u (q b)) (right-hit a b (d ∸ b) (cong (_+ b) (+∸ a b))))

    term : ℕ → V
    term i = scale (norm a b i) (q i)

    left : a < b + b → L.row f ≡ sum d term
    left range = sum-path d λ i le → cong (λ u → scale u (q i))
      (left-coefficient a b (d ∸ i) i (≤-∸-+-cancel le) range)

  -- For a ≥ 2b the normal form selects the input pair itself.
  normalize : Comparison → q b ≡ sum d term
  normalize eq with splitℕ-≤ (b + b) a
  ... | inr lt = sym right ∙ sym eq ∙ left lt
  ... | inl le = sym (isolate term
    (λ i _ ne → cong (λ u → scale u (q i)) (Column.miss a b i big (λ e → ne (sym e))))
    (cong (λ u → scale u (q b)) (Column.hit a b big)))
    where
    big = subst (_≤ a) (sym (double-as-sum b)) le
