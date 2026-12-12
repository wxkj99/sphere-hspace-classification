{-# OPTIONS --safe #-}
module Hopf.HeightInductionAdem where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-comm; +-suc; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; false; false≢true)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.NormalizationParity using (Normalization; normalization; power-clearance)

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]

  runit : ∀ {n} (x : Op n) → x +A zeroOp ≡ x
  runit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aComm a nul) ∙ Q.eq/ _ _ (aUnit a))

  head-odd : ∀ a b (p : 0 ≤ a) → choose₂ (predℕ b) a ≡ true
    → rep (ademTerm a b 0 p) ≡ Sq (a + b)
  head-odd a zero p odd with choose₂ 0 a
  ... | true = Q.eq/ _ _ (unitR (sq (a + 0)))
  ... | false = E.rec (false≢true odd)
  head-odd a (suc b) p odd with choose₂ b a
  ... | true = Q.eq/ _ _ (unitR (sq (a + suc b)))
  ... | false = E.rec (false≢true odd)

  cast-sq : ∀ {m n} (p : m ≡ n) → subst Op p (Sq m) ≡ Sq n
  cast-sq p = fromPathP (λ i → Sq (p i))

  cast-plus : ∀ {m n} (p : m ≡ n) (x y : Op m) → subst Op p (x +A y) ≡ subst Op p x +A subst Op p y
  cast-plus p x y = fromPathP (λ i → subst-filler Op p x i +A subst-filler Op p y i)

sq1-row : ∀ b → 1 < b + b → choose₂ (predℕ b) 1 ≡ true → Sq 1 *A Sq b ≡ Sq (suc b)
sq1-row b range odd = Q.eq/ _ _ (adem 1 b ≤-refl range)
  ∙ cong (_+A zeroOp) (head-odd 1 b _ odd) ∙ runit _

-- For Sq² Sqᵇ the u=1 bit is always one (column zero).
sq2-row : ∀ b → 2 < b + b → choose₂ (predℕ b) 2 ≡ true
  → Sq 2 *A Sq b ≡ Sq (2 + b) +A subst Op (+-comm (suc b) 1) (Sq (suc b) *A Sq 1)
sq2-row b range odd = Q.eq/ _ _ (adem 2 b zero-<suc range) ∙ runit _
  ∙ cong₂ _+A_ (head-odd 2 b _ odd) mid
  where
  q : suc b + 1 ≡ 2 + b
  q = ≤-∸-+-cancel {m = 1} {n = 2 + b} (≤-trans (≤-suc (≤-refl {m = 1})) ≤SumLeft)
  mid : rep (ademTerm 2 b 1 (≤-suc ≤-refl)) ≡ subst Op (+-comm (suc b) 1) (Sq (suc b) *A Sq 1)
  mid = sym (substCommSlice Raw Op (λ _ → rep) q (mul (sq (suc b)) (sq 1)))
    ∙ cong (λ p → subst Op p (Sq (suc b) *A Sq 1)) (isSetℕ _ _ q (+-comm (suc b) 1))

module Height (j : ℕ) (large : 2 ≤ j) where
  h = pow2 j
  private
    module N = Normalization (normalization 0 j large)
    b = h ∸ 1
    sh : suc b ≡ h
    sh = inj N.total-degree
      where
      inj : ∀ {m n} → suc m ≡ suc n → m ≡ n
      inj = cong predℕ

  c : Op (suc h)
  c = subst Op (cong suc sh) (Sq 2 *A Sq b)

  sq1-power : Sq 1 *A Sq h ≡ Sq (suc h)
  sq1-power = sq1-row h (<≤-trans room ≤SumLeft) (power-clearance j 1 room)
    where room = ≤-trans {k = 2} {m = 4} (≤-suc (≤-suc ≤-refl)) (pow2-mono large)

  -- The paper's uniform c identity in the presented algebra, including
  -- the cast on Sqʰ Sq¹. No normalization family or B-relation enters it.
  uniform-c : c ≡ (Sq 1 *A Sq h) +A subst Op (+-comm h 1) (Sq h *A Sq 1)
  uniform-c = cong (subst Op (cong suc sh)) (sq2-row b N.double-below N.gap-coefficient)
    ∙ fromPathP (λ i → Sq (suc (sh i)) +A subst Op (+-comm (sh i) 1) (Sq (sh i) *A Sq 1))
    ∙ cong (_+A subst Op (+-comm h 1) (Sq h *A Sq 1)) (sym sq1-power)
