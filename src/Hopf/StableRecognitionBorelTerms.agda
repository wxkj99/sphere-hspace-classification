{-# OPTIONS --safe #-}
module Hopf.StableRecognitionBorelTerms where

-- Ordered finite product syntax for the same X/Y basis.  X remembers
-- whether it is due on the current page; that flag does not change its
-- value or degree.  The differential is the explicit Leibniz term list.

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _·_; +-zero)
open import Cubical.Data.Bool using (Bool; false; true)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; map)
open import Hopf.StableRecognitionBorelFactor using (Basis; power; mixed)
import Hopf.StableRecognitionBorelGrading as Grade

module On (Index : Type) (weight : Index → ℕ) where
  data Term : Type where
    one : Term
    X : Bool → Index → Term
    Y : Index → Term
    _⊗_ : Term → Term → Term
  infixr 8 _⊗_

  p q : Term → ℕ
  p one = 0
  p (X due a) = 0
  p (Y a) = suc (weight a)
  p (u ⊗ v) = p u + p v
  q one = 0
  q (X due a) = weight a
  q (Y a) = 0
  q (u ⊗ v) = q u + q v

  d : Term → List Term
  d one = []
  d (X false a) = []
  d (X true a) = Y a ∷ []
  d (Y a) = []
  d (u ⊗ v) = map (λ z → z ⊗ v) (d u) ++ map (u ⊗_) (d v)

  y-power : Index → ℕ → Term
  y-power a zero = one
  y-power a (suc j) = Y a ⊗ y-power a j

  factor : Bool → Index → Basis → Term
  factor due a (power j) = y-power a j
  factor due a (mixed j) = X due a ⊗ y-power a j

  p-power : (a : Index) (j : ℕ) → p (y-power a j) ≡ j · suc (weight a)
  p-power a zero = refl
  p-power a (suc j) = cong (suc (weight a) +_) (p-power a j)

  q-power : (a : Index) (j : ℕ) → q (y-power a j) ≡ 0
  q-power a zero = refl
  q-power a (suc j) = q-power a j

  p-factor : (t : ℕ) (due : Bool) (a : Index) (b : Basis)
    → p (factor due a b) ≡ Grade.At.factor-p t (weight a) b
  p-factor t due a (power j) = p-power a j
  p-factor t due a (mixed j) = p-power a j

  q-factor : (t : ℕ) (due : Bool) (a : Index) (b : Basis)
    → q (factor due a b) ≡ Grade.At.factor-q t (weight a) b
  q-factor t due a (power j) = q-power a j
  q-factor t due a (mixed j) = cong (weight a +_) (q-power a j) ∙ +-zero (weight a)

  d-power : (a : Index) (j : ℕ) → d (y-power a j) ≡ []
  d-power a zero = refl
  d-power a (suc j) = cong (map (Y a ⊗_)) (d-power a j)

  d-keep : (a : Index) (b : Basis) → d (factor false a b) ≡ []
  d-keep a (power j) = d-power a j
  d-keep a (mixed j) = cong (map (X false a ⊗_)) (d-power a j)

  d-mixed : (a : Index) (j : ℕ)
    → d (factor true a (mixed j)) ≡ y-power a (suc j) ∷ []
  d-mixed a j = cong ((y-power a (suc j)) ∷_) (cong (map (X true a ⊗_)) (d-power a j))

  -- The only syntactic changes needed by deletion are removal of a
  -- unit factor and changing a surviving X's due flag. No permutation
  -- or exterior-algebra identity is used.
  data Same : Term → Term → Type where
    reflexive : (u : Term) → Same u u
    transitive : {u v w : Term} → Same u v → Same v w → Same u w
    unit-left : (u : Term) → Same (one ⊗ u) u
    flag : (before after : Bool) (a : Index) → Same (X before a) (X after a)
    tensor : {u u' v v' : Term} → Same u u' → Same v v' → Same (u ⊗ v) (u' ⊗ v')

  factor-flags : (before after : Bool) (a : Index) (b : Basis)
    → Same (factor before a b) (factor after a b)
  factor-flags before after a (power j) = reflexive (y-power a j)
  factor-flags before after a (mixed j) = tensor (flag before after a) (reflexive (y-power a j))

  same-p : {u v : Term} → Same u v → p u ≡ p v
  same-p (reflexive u) = refl
  same-p (transitive e f) = same-p e ∙ same-p f
  same-p (unit-left u) = refl
  same-p (flag before after a) = refl
  same-p (tensor e f) = cong₂ _+_ (same-p e) (same-p f)

  same-q : {u v : Term} → Same u v → q u ≡ q v
  same-q (reflexive u) = refl
  same-q (transitive e f) = same-q e ∙ same-q f
  same-q (unit-left u) = refl
  same-q (flag before after a) = refl
  same-q (tensor e f) = cong₂ _+_ (same-q e) (same-q f)
