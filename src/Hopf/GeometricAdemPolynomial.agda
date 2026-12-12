{-# OPTIONS --safe #-}
module Hopf.GeometricAdemPolynomial where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; _⊕_)
import Cubical.Data.Empty
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
open import Cubical.Algebra.AbGroup.Instances.IntMod using (ℤ/2)
import Cubical.Cohomology.EilenbergMacLane.Base as E
open import LW.CohBase using (H)
open import LW.AdemRows using (doubleH)
open import Hopf.GeometricAdemScalar using (probe)

Bits = ℕ → Bool
nil : Bits
nil _ = false
unit : ℕ → Bits
unit k p with discreteℕ k p
... | yes _ = true
... | no _ = false

private
  forget : ℕ → Bits → Bits
  forget n f p with discreteℕ n p
  ... | yes _ = false
  ... | no _ = f p

  part : ℕ → Bits → Bits
  part n f with f n
  ... | true = unit n
  ... | false = nil

  reconstruct : ∀ n f p → f p ≡ forget n f p ⊕ part n f p
  reconstruct n f p with discreteℕ n p
  ... | yes e with f n | cong f e
  ...   | true | q = sym q ∙ sym (unit-hit e)
    where
    unit-hit : ∀ {i j} → i ≡ j → unit i j ≡ true
    unit-hit {i} {j} r with discreteℕ i j
    ... | yes _ = refl
    ... | no nr = Cubical.Data.Empty.rec (nr r)
  ...   | false | q = sym q
  reconstruct n f p | no ne with f n
  ...   | false = right0 (f p)
    where
    right0 : ∀ b → b ≡ b ⊕ false
    right0 false = refl
    right0 true = refl
  ...   | true with discreteℕ n p | f p
  ...     | yes e | _ = Cubical.Data.Empty.rec (ne e)
  ...     | no _ | false = refl
  ...     | no _ | true = refl

  shuffleB : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffleB false false c d = refl
  shuffleB false true false d = refl
  shuffleB false true true false = refl
  shuffleB false true true true = refl
  shuffleB true false false d = refl
  shuffleB true false true false = refl
  shuffleB true false true true = refl
  shuffleB true true false false = refl
  shuffleB true true false true = refl
  shuffleB true true true false = refl
  shuffleB true true true true = refl

  probe+ : ∀ f g p e → probe (λ i → f i ⊕ g i) p e ≡ probe f p e ⊕ probe g p e
  probe+ f g p zero = refl
  probe+ f g p (suc e) = cong₂ _⊕_ (probe+ f g p e) (probe+ f g (suc p) e)
    ∙ shuffleB (probe f p e) (probe g p e) (probe f (suc p) e) (probe g (suc p) e)

  probe0 : ∀ p e → probe nil p e ≡ false
  probe0 p zero = refl
  probe0 p (suc e) = cong₂ _⊕_ (probe0 p e) (probe0 (suc p) e)

module Rows {X : Type} (n : ℕ) where
  V = H n X
  z : V
  z = E.0ₕ n {G = ℤ/2}
  _⊞_ : V → V → V
  _⊞_ = E._+ₕ_ {n = n} {G = ℤ/2}
  scale : Bool → V → V
  scale false v = z
  scale true v = v

  private
    shuffle : ∀ a b c d → (a ⊞ b) ⊞ (c ⊞ d) ≡ (a ⊞ c) ⊞ (b ⊞ d)
    shuffle a b c d = sym (assoc a b (c ⊞ d)) ∙ cong (a ⊞_)
      (assoc b c d ∙ cong (λ s → s ⊞ d) (E.commₕ n {G = ℤ/2} b c) ∙ sym (assoc c b d)) ∙ assoc a c (b ⊞ d)
      where assoc = E.assocₕ n {G = ℤ/2}
    scale+ : ∀ a b v → scale (a ⊕ b) v ≡ scale a v ⊞ scale b v
    scale+ false b v = sym (E.lUnitₕ n (scale b v))
    scale+ true false v = sym (E.rUnitₕ n v)
    scale+ true true v = sym (doubleH n v)

  sum : ℕ → (ℕ → V) → V
  sum zero f = f 0
  sum (suc k) f = sum k f ⊞ f (suc k)

  sum-path : ∀ k {f g} → (∀ i → i ≤ k → f i ≡ g i) → sum k f ≡ sum k g
  sum-path zero h = h 0 ≤-refl
  sum-path (suc k) h = cong₂ _⊞_ (sum-path k (λ i p → h i (≤-suc p))) (h (suc k) ≤-refl)

  sum-zero : ∀ k → sum k (λ _ → z) ≡ z
  sum-zero zero = refl
  sum-zero (suc k) = cong (_⊞ z) (sum-zero k) ∙ E.rUnitₕ n z

  -- Each column is the monomial z^p (1+z)^e times a class q_i.
  module Side (d : ℕ) (p e : ℕ → ℕ) (q : ℕ → V) where
    term : Bits → ℕ → V
    term f i = scale (probe f (p i) (e i)) (q i)
    row : Bits → V
    row f = sum d (term f)
    row0 : row nil ≡ z
    row0 = sum-path d (λ i _ → cong (λ b → scale b (q i)) (probe0 (p i) (e i))) ∙ sum-zero d
    row+ : ∀ f g → row (λ i → f i ⊕ g i) ≡ row f ⊞ row g
    row+ f g = go d
      where
      point : ∀ i → term (λ j → f j ⊕ g j) i ≡ term f i ⊞ term g i
      point i = cong (λ b → scale b (q i)) (probe+ f g (p i) (e i)) ∙ scale+ (probe f (p i) (e i)) (probe g (p i) (e i)) (q i)
      go : ∀ k → sum k (term (λ j → f j ⊕ g j)) ≡ sum k (term f) ⊞ sum k (term g)
      go zero = point 0
      go (suc k) = cong₂ _⊞_ (go k) (point (suc k)) ∙ shuffle (sum k (term f)) (sum k (term g)) (term f (suc k)) (term g (suc k))

  -- For any bounded linear test f, comparison follows from plain monomial
  -- coefficient comparisons (unit k), NOT from an assumed tested identity.
  module Compare (d : ℕ) (p e : ℕ → ℕ) (q : ℕ → V) where
    module L = Side d p e q
    module R = Side d e p q
    Coefficients = ∀ k → L.row (unit k) ≡ R.row (unit k)
    tested : Coefficients → ∀ k f → (∀ i → k ≤ i → f i ≡ false) → L.row f ≡ R.row f
    tested c zero f bound = cong L.row (funExt (λ i → bound i zero-≤)) ∙ L.row0 ∙ sym R.row0
      ∙ cong R.row (sym (funExt (λ i → bound i zero-≤)))
    tested c (suc k) f bound = cong L.row decomp ∙ L.row+ g h
      ∙ cong₂ _⊞_ (tested c k g shorter) single ∙ sym (R.row+ g h) ∙ cong R.row (sym decomp)
      where
      g = forget k f
      h = part k f
      decomp = funExt (reconstruct k f)
      shorter : ∀ i → k ≤ i → g i ≡ false
      shorter i le with discreteℕ k i
      ... | yes _ = refl
      ... | no ne = bound i (≤→< le ne)
      single : L.row h ≡ R.row h
      single with f k
      ... | false = L.row0 ∙ sym R.row0
      ... | true = c k
