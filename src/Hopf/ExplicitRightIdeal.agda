{-# OPTIONS --safe #-}
module Hopf.ExplicitRightIdeal where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Transport using (substComposite; substCommSlice)
open import Cubical.Data.Nat using (ℕ; zero; suc; predℕ; _+_; _∸_; +-assoc)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (true; false; false≢true)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no)
open import Cubical.Induction.WellFounded using (module WFI)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.Dimensions using (pow2; pow2-mono; power?)
open import Hopf.BinaryAdem using (split-nonpower)
import Hopf.AdemPresentation as A
open A using (Op; Sq; zeroOp; _+A_; _*A_; Raw; choose₂; fold≤; ademTerm)

-- A finite sum with an explicit last letter and degree balance on each term.
data Expansion (j n : ℕ) : Type where
  none : Expansion j n
  term : {k : ℕ} (l : ℕ) → l < j → k + pow2 l ≡ n → Op k → Expansion j n → Expansion j n

realize : ∀ {j n} → Expansion j n → Op n
realize none = zeroOp
realize (term l h p w e) = subst Op p (w *A Sq (pow2 l)) +A realize e

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]

  unit : ∀ {n} (x : Op n) → zeroOp +A x ≡ x
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (A.aUnit a))
  comm : ∀ {n} (x y : Op n) → x +A y ≡ y +A x
  comm = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ a b → Q.eq/ _ _ (A.aComm a b))
  assoc : ∀ {n} (x y z : Op n) → x +A (y +A z) ≡ (x +A y) +A z
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (A.aAssoc a b c))
  cancel : ∀ {n} (x : Op n) → x +A x ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ a → Q.eq/ _ _ (A.char2 a))
  runit : ∀ {n} (x : Op n) → x +A zeroOp ≡ x
  runit x = comm x zeroOp ∙ unit x
  dist : ∀ {i n} (x : Op i) (y z : Op n) → x *A (y +A z) ≡ (x *A y) +A (x *A z)
  dist = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ a b c → Q.eq/ _ _ (A.distL a b c))
  annih : ∀ {i n} (x : Op i) → x *A zeroOp {n} ≡ zeroOp
  annih {n = n} x = cong (x *A_) (sym (cancel (zeroOp {n}))) ∙ dist x zeroOp zeroOp ∙ cancel (x *A zeroOp {n})
  assocP : ∀ {i k r} (x : Op i) (y : Op k) (z : Op r)
    → PathP (λ t → Op (+-assoc i k r t)) (x *A (y *A z)) ((x *A y) *A z)
  assocP {i} {k} {r} x y z = toPathP (assocEq x y z)
    where
    assocEq : (x : Op i) (y : Op k) (z : Op r) → subst Op (+-assoc i k r) (x *A (y *A z)) ≡ (x *A y) *A z
    assocEq = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) λ a b c →
      substCommSlice Raw Op (λ _ → rep) (+-assoc i k r) (A.mul a (A.mul b c)) ∙ Q.eq/ _ _ (A.mAssoc a b c)

append : ∀ {j n} → Expansion j n → Expansion j n → Expansion j n
append none f = f
append (term l h p w e) f = term l h p w (append e f)

realize-append : ∀ {j n} (e f : Expansion j n) → realize (append e f) ≡ realize e +A realize f
realize-append none f = sym (unit (realize f))
realize-append (term l h p w e) f = cong (subst Op p (w *A Sq (pow2 l)) +A_) (realize-append e f) ∙ assoc (subst Op p (w *A Sq (pow2 l))) (realize e) (realize f)

prefix : ∀ {j k n} → Op k → Expansion j n → Expansion j (k + n)
prefix x none = none
prefix {k = k} x (term {d} l h p w e) = term l h (sym (+-assoc k d (pow2 l)) ∙ cong (k +_) p) (x *A w) (prefix x e)

realize-prefix : ∀ {j k n} (x : Op k) (e : Expansion j n) → realize (prefix x e) ≡ x *A realize e
realize-prefix x none = sym (annih x)
realize-prefix {k = k} x (term {d} l h p w e) = cong₂ _+A_ headEq (realize-prefix x e) ∙ sym (dist x _ _)
  where
  z = Sq (pow2 l)
  s = sym (+-assoc k d (pow2 l))
  headEq = substComposite Op s (cong (k +_) p) ((x *A w) *A z)
    ∙ cong (subst Op (cong (k +_) p)) (fromPathP (λ t → assocP x w z (~ t)))
    ∙ substCommSlice Op (λ n → Op (k + n)) (λ _ y → x *A y) p (w *A z)

private
  W : (j : ℕ) → ∀ {n} → Op n → Type
  W j {n} x = Σ[ e ∈ Expansion j n ] (x ≡ realize e)

  castW : ∀ {j m n} (p : m ≡ n) (x : Op m) → W j x → W j (subst Op p x)
  castW {j} p x (e , path) = subst (Expansion j) p e ,
    (cong (subst Op p) path ∙ substCommSlice (Expansion j) Op (λ _ → realize) p e)

  timesW : ∀ {j k n} (w : Op k) (x : Op n) → W j x → W j (w *A x)
  timesW w x (e , path) = prefix w e , (cong (w *A_) path ∙ sym (realize-prefix w e))

  generator : ∀ {j} (l : ℕ) → l < j → W j (Sq (pow2 l))
  generator l h = term {k = 0} l h refl (Sq 0) none , sym
    (runit (subst Op refl (Sq 0 *A z)) ∙ substRefl {B = Op} (Sq 0 *A z) ∙ Q.eq/ _ _ (A.unitL (A.sq (pow2 l))))
    where z = Sq (pow2 l)

  -- Strengthen NonPowerAdem.from-coefficient during construction: instead
  -- of packing a right Sq into an abstract Products field, expand it while
  -- its index and the strict decrease are still available.
  first : ∀ a b → choose₂ (predℕ b) a ≡ true → (p : 0 ≤ a)
        → rep (ademTerm a b 0 p) ≡ Sq (a + b)
  first a zero odd p with choose₂ 0 a
  ... | false = E.rec (false≢true odd)
  ... | true = Q.eq/ _ _ (A.unitR (A.sq (a + 0)))
  first a (suc b) odd p with choose₂ b a
  ... | false = E.rec (false≢true odd)
  ... | true = Q.eq/ _ _ (A.unitR (A.sq (a + suc b)))

  isolate : ∀ {j n} (x : Op n) (a : ℕ) (f : (u : ℕ) → u ≤ a → Raw n)
    → ((p : 0 ≤ a) → rep (f 0 p) ≡ x)
    → ((u : ℕ) (p : suc u ≤ a) → W j (rep (f (suc u) p)))
    → Σ[ e ∈ Expansion j n ] (rep (fold≤ a A.add f) ≡ x +A realize e)
  isolate x zero f hd tl = none , (hd ≤-refl ∙ sym (runit x))
  isolate x (suc a) f hd tl = append e f′ ,
    (cong₂ _+A_ (ih .snd) (end .snd) ∙ sym (assoc x (realize e) (realize f′)) ∙ cong (x +A_) (sym (realize-append e f′)))
    where
    ih = isolate x a (λ n p → f n (≤-suc p)) (λ p → hd (≤-suc p)) (λ u p → tl u (≤-suc p))
    end = tl a ≤-refl
    e = ih .fst
    f′ = end .fst

  expand-coefficient : ∀ {j} a b → 0 < a → a < b → choose₂ (predℕ b) a ≡ true
    → ((t : ℕ) → 0 < t → t < a + b → W j (Sq t)) → W j (Sq (a + b))
  expand-coefficient {j} a b pos strict odd smaller = append (lhs .fst) e ,
    (sym (runit x) ∙ cong (x +A_) (sym (cancel v)) ∙ assoc x v v
      ∙ cong (_+A v) (sym relation ∙ lhs .snd) ∙ sym (realize-append (lhs .fst) e))
    where
    x = Sq (a + b)
    lhs = timesW (Sq a) (Sq b) (smaller b (<-trans pos strict) (<-+ʳ pos))
    later : ∀ u (p : suc u ≤ a) → W j (rep (ademTerm a b (suc u) p))
    later u p with ≤Dec (suc u + suc u) a | choose₂ (b ∸ suc (suc u)) (a ∸ (suc u + suc u))
    ... | no _ | _ = none , refl
    ... | yes _ | false = none , refl
    ... | yes _ | true = result .fst , sym (substCommSlice Raw Op (λ _ → rep) grade raw) ∙ result .snd
      where
      d = (a + b) ∸ suc u
      grade = ≤-∸-+-cancel (≤-trans p ≤SumLeft)
      raw = A.mul (A.sq d) (A.sq (suc u))
      result = castW grade (rep raw) (timesW (Sq d) (Sq (suc u))
        (smaller (suc u) zero-<suc (<≤-trans (≤<-trans p strict) ≤SumRight)))
    parts = isolate x a (ademTerm a b) (first a b odd) later
    e = parts .fst
    v = realize e
    relation = Q.eq/ _ _ (A.adem a b pos (<≤-trans strict ≤SumLeft)) ∙ parts .snd

  below : ∀ i j → pow2 i < pow2 j → i < j
  below i j bound with splitℕ-≤ j i
  ... | inl le = E.rec (<-irrefl (<≤-trans bound (pow2-mono le)))
  ... | inr strict = strict

  module Square (j : ℕ) where
    Goal : ℕ → Type
    Goal n = 0 < n → n < pow2 j → W j (Sq n)

    step : (n : ℕ) → (∀ t → t < n → Goal t) → Goal n
    step zero ih pos bound = E.rec (¬-<-zero pos)
    step 1 ih pos bound = generator 0 (below 0 j bound)
    step n@(suc (suc _)) ih pos bound with power? n
    ... | yes (l , p) = subst (λ r → W j (Sq r)) (sym p)
      (generator l (below l j (subst (_< pow2 j) p bound)))
    ... | no np with split-nonpower n (suc-≤-suc (suc-≤-suc zero-≤)) np
    ... | l , a , apos , strict , grade , odd = subst (λ r → W j (Sq r)) grade
      (expand-coefficient a (pow2 l) apos strict odd λ t tpos less →
        let h = subst (t <_) grade less in ih t h tpos (<-trans h bound))

expandSq : (j u : ℕ) → 0 < u → u < pow2 j → Σ[ e ∈ Expansion j u ] (Sq u ≡ realize e)
expandSq j = WFI.induction <-wellfounded {P = Square.Goal j} (Square.step j)
