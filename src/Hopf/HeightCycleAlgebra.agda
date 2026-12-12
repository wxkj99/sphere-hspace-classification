{-# OPTIONS --safe #-}
module Hopf.HeightCycleAlgebra where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-assoc; +-comm; +-zero; isSetℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; false; true≢false; false≢true)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.NormalizationParity using (Normalization; normalization; power-clearance)
open import Hopf.HeightCycleParity using (adem-interior)
open import Hopf.HeightInductionAdem using (sq2-row; module Height)

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]
  runit : ∀ {n} (a : Op n) → a +A zeroOp ≡ a
  runit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (aComm a nul) ∙ Q.eq/ _ _ (aUnit a))

  first : ∀ a b (p : 0 ≤ a) → choose₂ (predℕ b) a ≡ true → rep (ademTerm a b 0 p) ≡ Sq (a + b)
  first a zero p odd with choose₂ 0 a
  ... | true = Q.eq/ _ _ (unitR (sq (a + 0)))
  ... | false = E.rec (false≢true odd)
  first a (suc b) p odd with choose₂ b a
  ... | true = Q.eq/ _ _ (unitR (sq (a + suc b)))
  ... | false = E.rec (false≢true odd)

  collapse : ∀ {n} k (f : (u : ℕ) → u ≤ k → Raw n) (a : Op n)
    → (∀ le → rep (f 0 le) ≡ a) → (∀ u le → rep (f (suc u) le) ≡ zeroOp)
    → rep (fold≤ k add f) ≡ a
  collapse zero f a first later = first ≤-refl
  collapse (suc k) f a first later = cong₂ _+A_ (collapse k (λ u le → f u (≤-suc le)) a
    (λ le → first (≤-suc le)) (λ u le → later u (≤-suc le))) (later k ≤-refl) ∙ runit a

pred-power-row : ∀ j a → suc a ≡ pow2 j → 0 < a → Sq a *A Sq (pow2 j) ≡ Sq (a + pow2 j)
pred-power-row j a p positive = Q.eq/ _ _ (adem a h positive (≤-trans below ≤SumLeft))
  ∙ collapse a (ademTerm a h) (Sq (a + h))
    (λ le → first a h le (power-clearance j a below)) later
  where
  h = pow2 j
  below : a < h
  below = subst (suc a ≤_) p ≤-refl
  later : ∀ u le → rep (ademTerm a h (suc u) le) ≡ zeroOp
  later u le with ≤Dec (suc u + suc u) a | choose₂ (h ∸ suc (suc u)) (a ∸ (suc u + suc u)) | adem-interior j a (suc u) p
  ... | no _ | _ | _ = refl
  ... | yes d | false | _ = refl
  ... | yes d | true | coefficient = E.rec (true≢false (coefficient d zero-<suc))

private
  Gr = Σ ℕ Op
  tag : ∀ n → Op n → Gr
  tag n a = n , a
  untag : ∀ n {a b : Op n} → tag n a ≡ tag n b → a ≡ b
  untag n {a} {b} e = subst (λ p → PathP (λ i → Op (p i)) a b)
    (isSetℕ _ _ (cong fst e) refl) (λ i → e i .snd)
  cast : ∀ {n m} (p : n ≡ m) (a : Op n) → tag m (subst Op p a) ≡ tag n a
  cast p a i = tag (p (~ i)) (subst-filler Op p a (~ i))
  _∙G_ : Gr → Gr → Gr
  (n , a) ∙G (m , b) = n + m , a *A b
  assoc : ∀ n m l (a : Op n) (b : Op m) (c : Op l) →
    tag n a ∙G (tag m b ∙G tag l c) ≡ (tag n a ∙G tag m b) ∙G tag l c
  assoc n m l a b c = sym (cast (+-assoc n m l) (a *A (b *A c))) ∙ cong (tag _)
    (Q.elimProp3 {P = λ a b c → subst Op (+-assoc n m l) (a *A (b *A c)) ≡ (a *A b) *A c} (λ _ _ _ → Q.squash/ _ _) (λ x y z → sym (substCommSlice Raw Op (λ _ → rep)
       (+-assoc n m l) (mul x (mul y z))) ∙ Q.eq/ _ _ (mAssoc x y z)) a b c)

module HeightCycle (j : ℕ) (large : 2 ≤ j) where
  open Height j large using (h; c; sq1-power)
  h₂ = pow2 (suc j)
  private
    module N = Normalization (normalization 0 j large)
    module N′ = Normalization (normalization 0 (suc j) (≤-suc large))
    a = h ∸ 1
    b = h₂ ∸ 1
    sh : suc a ≡ h
    sh = cong predℕ N.total-degree
    sb : suc b ≡ h₂
    sb = cong predℕ N′.total-degree
    positive : 0 < a
    positive = N.gap-positive
    p : a + h ≡ b
    p = cong predℕ (cong (_+ h) sh) ∙ sym (cong predℕ sb)

  opaque
    composite : c *A Sq h ≡ Sq (suc h₂) +A subst Op (+-comm h₂ 1) (Sq h₂ *A Sq 1)
    composite = untag (suc h₂) (cong (_∙G tag h (Sq h)) (cast (cong suc sh) (Sq 2 *A Sq a))
      ∙ sym (assoc 2 a h (Sq 2) (Sq a) (Sq h))
      ∙ cong (tag 2 (Sq 2) ∙G_) (cong (tag (a + h)) (pred-power-row j a sh positive)
        ∙ (λ i → tag (p i) (Sq (p i))))
      ∙ cong (tag (2 + b)) (sq2-row b N′.double-below N′.gap-coefficient)
      ∙ (λ i → tag (suc (sb i)) (Sq (suc (sb i)) +A subst Op (+-comm (sb i) 1) (Sq (sb i) *A Sq 1))))
