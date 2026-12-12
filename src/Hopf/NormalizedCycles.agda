{-# OPTIONS --safe #-}
module Hopf.NormalizedCycles where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; predℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation as A
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.CycleModule
open import Hopf.ExpansionCoordinates using (finish)
open import Hopf.ExplicitRightIdeal using (Expansion; none; realize; prefix; realize-prefix; append; realize-append; expandSq)
open import Hopf.NormalizationParity using (Normalization; normalization; pred-diagonal; power-clearance)

private
  rep : ∀ {n} → Raw n → Op n
  rep = Q.[_]

  unit : ∀ {n} (x : Op n) → zeroOp +A x ≡ x
  unit = Q.elimProp (λ _ → Q.squash/ _ _) (λ w → Q.eq/ _ _ (aUnit w))
  comm : ∀ {n} (x y : Op n) → x +A y ≡ y +A x
  comm = Q.elimProp2 (λ _ _ → Q.squash/ _ _) (λ v w → Q.eq/ _ _ (aComm v w))
  assoc : ∀ {n} (x y z : Op n) → x +A (y +A z) ≡ (x +A y) +A z
  assoc = Q.elimProp3 (λ _ _ _ → Q.squash/ _ _) (λ u v w → Q.eq/ _ _ (aAssoc u v w))
  cancel : ∀ {n} (x : Op n) → x +A x ≡ zeroOp
  cancel = Q.elimProp (λ _ → Q.squash/ _ _) (λ w → Q.eq/ _ _ (char2 w))
  right-unit : ∀ {n} (x : Op n) → x +A zeroOp ≡ x
  right-unit x = comm x zeroOp ∙ unit x

  half-bound : ∀ {u a b} → u + u ≤ a → a < b + b → u < b
  half-bound {u} {a} {b} fits adem-range with splitℕ-≤ b u
  ... | inl b≤u = E.rec (<-asym adem-range (≤-trans (≤-+-≤ b≤u b≤u) fits))
  ... | inr u<b = u<b

  headValue : ∀ n → Bool → Op n
  headValue n false = zeroOp
  headValue n true = Sq n

  -- Only the head can survive with a non-lower right factor. Its Sq⁰
  -- disappears by the presentation's right-unit edge.
  head-term : ∀ a b (p : 0 ≤ a) → rep (ademTerm a b 0 p) ≡ headValue (a + b) (choose₂ (predℕ b) a)
  head-term a zero p with choose₂ 0 a
  ... | false = refl
  ... | true = Q.eq/ _ _ (unitR (sq (a + 0)))
  head-term a (suc b) p with choose₂ b a
  ... | false = refl
  ... | true = Q.eq/ _ _ (unitR (sq (a + suc b)))

Witness : ∀ j {n} → Op n → Type
Witness j {n} x = Σ[ e ∈ Expansion j n ] (x ≡ realize e)

module Rows (j : ℕ) where
  private
    small : ∀ u → 0 < u → u < pow2 j → Witness j (Sq u)
    small = expandSq j

    sumW : ∀ {n} {x y : Op n} → Witness j x → Witness j y → Witness j (x +A y)
    sumW (e , p) (f , q) = append e f , cong₂ _+A_ p q ∙ sym (realize-append e f)

    timesW : ∀ {i n} (x : Op i) {y : Op n} → Witness j y → Witness j (x *A y)
    timesW x (e , p) = prefix x e , cong (x *A_) p ∙ sym (realize-prefix x e)

    later : ∀ a b u (p : suc u ≤ a) → a < b + b → b ≤ pow2 j → Witness j (rep (ademTerm a b (suc u) p))
    later a b u p h le with ≤Dec (suc u + suc u) a | choose₂ (b ∸ suc (suc u)) (a ∸ (suc u + suc u))
    ... | no _ | _ = none , refl
    ... | yes _ | false = none , refl
    ... | yes fits | true = result
      where
      grade : ((a + b) ∸ suc u) + suc u ≡ a + b
      grade = ≤-∸-+-cancel (≤-trans p ≤SumLeft)
      mon = mul (sq ((a + b) ∸ suc u)) (sq (suc u))
      cast : ∀ {m n} (w : Raw m) (s : m ≡ n) → Witness j (rep w) → Witness j (rep (subst Raw s w))
      cast {m} w = J (λ n s → Witness j (rep w) → Witness j (rep (subst Raw s w)))
        (subst (Witness j) (sym (cong rep (substRefl {B = Raw} w))))
      result = cast mon grade (timesW (Sq ((a + b) ∸ suc u)) (small (suc u) zero-<suc (<≤-trans (half-bound fits h) le)))

    isolate : ∀ {n} (x : Op n) (a : ℕ) (f : (u : ℕ) → u ≤ a → Raw n)
      → ((p : 0 ≤ a) → rep (f 0 p) ≡ x)
      → ((u : ℕ) (p : suc u ≤ a) → Witness j (rep (f (suc u) p)))
      → Σ[ e ∈ Expansion j n ] (rep (fold≤ a add f) ≡ x +A realize e)
    isolate x zero f hd tl = none , hd ≤-refl ∙ sym (right-unit x)
    isolate x (suc a) f hd tl = append e f′ , cong₂ _+A_ p q ∙ sym (assoc x (realize e) (realize f′))
      ∙ cong (x +A_) (sym (realize-append e f′))
      where
      ih = isolate x a (λ u le → f u (≤-suc le)) (λ le → hd (≤-suc le)) (λ u le → tl u (≤-suc le))
      e = ih .fst
      p = ih .snd
      f′ = tl a ≤-refl .fst
      q = tl a ≤-refl .snd

    row : ∀ a b (bit : Bool) → 0 < a → a < b + b → b ≤ pow2 j → choose₂ (predℕ b) a ≡ bit
      → Σ[ e ∈ Expansion j (a + b) ] (Sq a *A Sq b ≡ headValue (a + b) bit +A realize e)
    row a b bit pos range le parity = e , Q.eq/ _ _ (adem a b pos range) ∙ p
      where
      pieces = isolate (headValue (a + b) bit) a (ademTerm a b)
        (λ h → head-term a b h ∙ cong (headValue (a + b)) parity) (λ u h → later a b u h range le)
      e = pieces .fst
      p = pieces .snd

  diagonal : ∀ b → 0 < b → b ≤ pow2 j → choose₂ (predℕ b) b ≡ false → Witness j (Sq b *A Sq b)
  diagonal b pos le even = e , p ∙ unit (realize e)
    where
    pieces = row b b false pos (<-+-≤ pos ≤-refl) le even
    e = pieces .fst
    p = pieces .snd

  -- Invert a second row in characteristic two: if its left side already
  -- ends in a low square, the odd head is also in the SAME lower ideal.
  alternate : ∀ d c → 0 < d → d < c + c → 0 < c → c < pow2 j
    → choose₂ (predℕ c) d ≡ true → Witness j (Sq (d + c))
  alternate d c pos range cpos low odd = subst (Witness j) back (sumW (subst (Witness j) p lhs) tailW)
    where
    pieces = row d c true pos range (<-weaken low) odd
    e = pieces .fst
    p = pieces .snd
    lhs = timesW (Sq d) (small c cpos low)
    tailW : Witness j (realize e)
    tailW = e , refl
    x = Sq (d + c)
    v = realize e
    back : (x +A v) +A v ≡ x
    back = sym (assoc x v v) ∙ cong (x +A_) (cancel v) ∙ right-unit x

  first-row : ∀ a b → 0 < a → a < b + b → b ≤ pow2 j → choose₂ (predℕ b) a ≡ true
    → Witness j (Sq (a + b)) → Witness j (Sq a *A Sq b)
  first-row a b pos range le odd hd = subst (Witness j) (sym p) (sumW hd (e , refl))
    where
    pieces = row a b true pos range le odd
    e = pieces .fst
    p = pieces .snd

private
  separated : ∀ i j → suc (suc i) ≤ j → Witness j (Sq (pow2 i) *A Sq (pow2 j))
  separated i j g = Rows.first-row j a b (pow2-positive i) (<≤-trans a<b ≤SumLeft) ≤-refl
    (power-clearance j a a<b) head-in-ideal
    where
    a = pow2 i
    b = pow2 j
    c = b ∸ a
    module N = Normalization (normalization i j g)
    a<b : a < b
    a<b = <≤-trans (<-+-≤ (pow2-positive i) ≤-refl) (pow2-mono {suc i} {j} (<-weaken g))
    head-in-ideal : Witness j (Sq (a + b))
    head-in-ideal = subst (λ n → Witness j (Sq n)) N.total-degree
      (Rows.alternate j (a + a) c N.double-positive N.double-below N.gap-positive N.gap-below N.gap-coefficient)

-- The witness is an actual finite list. Each term ends with an explicitly
-- indexed Sq^(2^l), l < j; no quotient or truncation elimination is needed.
lower-expansion : ∀ i j → i ≤ j → ¬ (j ≡ suc i) → Witness j (Sq (pow2 i) *A Sq (pow2 j))
lower-expansion i j le gap with ≤-split le
... | inl below = separated i j (≤→< below (λ p → gap (sym p)))
... | inr same = subst (λ k → Witness j (Sq (pow2 k) *A Sq b)) (sym same)
    (Rows.diagonal j b pos ≤-refl (pred-diagonal b pos))
  where
  b = pow2 j
  pos = pow2-positive j

private
  choose-cycle : ∀ i j → i ≤ j → ¬ (j ≡ suc i)
    → Σ[ z ∈ Cycle j (cycleDegree i j) ] (z .fst j ≤-refl (pow2 i) refl ≡ Sq (pow2 i))
  choose-cycle i j le gap with lower-expansion i j le gap
  ... | e , same = finish i j e same

normalizedCycles : NormalizedFamily
cycles normalizedCycles i j le gap = choose-cycle i j le gap .fst
leading normalizedCycles i j le gap = choose-cycle i j le gap .snd
