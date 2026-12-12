{-# OPTIONS --safe #-}
module Hopf.HeightInductionPairing where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ; +-assoc; +-zero)
open import Cubical.Data.Nat.Order using (_<_; _≤_)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; ⊕-assoc; ⊕-comm; ⊕-identityʳ; and-zeroʳ; isSetBool)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation as A
open import Hopf.Dimensions using (pow2)

-- States (p,q) represent t₁^(2^p h) t₂^(2^q h). The rectangle
-- 0 ≤ p ≤ 1, 0 ≤ q ≤ 2 is closed under taking intermediate states;
-- leaving it cannot contribute to the terminal coefficient.
data Cell : Type where
  oo xo oi xi ot xt : Cell

V = Cell → Bool

_+v_ : V → V → V
(f +v g) k = f k ⊕ g k

zv : V
zv _ = false

scale : Bool → V → V
scale false _ = zv
scale true f = f

basis : Cell → V
basis oo oo = true
basis xo xo = true
basis oi oi = true
basis xi xi = true
basis ot ot = true
basis xt xt = true
basis _ _ = false

private
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = sym (⊕-assoc a b _) ∙ cong (a ⊕_) (⊕-assoc b c d ∙ cong (_⊕ d) (⊕-comm b c) ∙ sym (⊕-assoc c b d)) ∙ ⊕-assoc a c _

  xx : (a : Bool) → a ⊕ a ≡ false
  xx false = refl
  xx true = refl

  scalar-plus : ∀ a b (v : V) → scale (a ⊕ b) v ≡ scale a v +v scale b v
  scalar-plus false b v = refl
  scalar-plus true false v = funExt (λ k → sym (⊕-identityʳ (v k)))
  scalar-plus true true v = funExt (λ k → sym (xx (v k)))

sum6 : (Cell → V) → V
sum6 f = f oo +v (f xo +v (f oi +v (f xi +v (f ot +v f xt))))

extend : (Cell → V) → V → V
extend col v = sum6 (λ k → scale (v k) (col k))

private
  sum+ : (f g : Cell → V) → sum6 (λ k → f k +v g k) ≡ sum6 f +v sum6 g
  sum+ f g = funExt λ t →
    let F : Cell → Bool
        F = λ k → f k t
        G : Cell → Bool
        G = λ k → g k t
        step : ∀ k l r {w : Bool} → w ≡ l ⊕ r → (F k ⊕ G k) ⊕ w ≡ (F k ⊕ l) ⊕ (G k ⊕ r)
        step k l r p = cong ((F k ⊕ G k) ⊕_) p ∙ shuffle (F k) (G k) l r
    in step oo _ _ (step xo _ _ (step oi _ _ (step xi _ _ (shuffle (F ot) (G ot) (F xt) (G xt)))))

  ext+ : ∀ col u v → extend col (u +v v) ≡ extend col u +v extend col v
  ext+ col u v = cong sum6 (funExt (λ k → scalar-plus (u k) (v k) (col k))) ∙ sum+ (λ k → scale (u k) (col k)) (λ k → scale (v k) (col k))

  -- Reassembling from columns recovers the original vector.
  ext-id : ∀ v → extend basis v ≡ v
  ext-id v = funExt λ k → (λ i → bit oo k i ⊕ (bit xo k i ⊕ (bit oi k i ⊕ (bit xi k i ⊕ (bit ot k i ⊕ bit xt k i))))) ∙ collapse k
    where
    coeff : ∀ s x k → scale s (basis x) k ≡ basis x k and s
    coeff false x k = sym (and-zeroʳ (basis x k))
    coeff true x k with basis x k
    ... | false = refl
    ... | true = refl
    bit : ∀ x k → scale (v x) (basis x) k ≡ basis x k and v x
    bit = λ x k → coeff (v x) x k
    at : Cell → Cell → Bool
    at = λ x k → basis x k and v x
    collapse : ∀ k → (at oo k ⊕ (at xo k ⊕ (at oi k ⊕ (at xi k ⊕ (at ot k ⊕ at xt k))))) ≡ v k
    collapse oo = ⊕-identityʳ _
    collapse xo = ⊕-identityʳ _
    collapse oi = ⊕-identityʳ _
    collapse xi = ⊕-identityʳ _
    collapse ot = ⊕-identityʳ _
    collapse xt = refl

eqb : ℕ → ℕ → Bool
eqb n m with discreteℕ n m
... | yes _ = true
... | no _ = false

module At (j : ℕ) where
  h = pow2 j
  h₂ = h + h
  h₃ = h + h₂
  -- Positive square columns from the Cartan action: on either dyadic
  -- factor a nonidentity square must double its exponent. No lookup
  -- in the Steenrod algebra or assumption about B is made here.
  column : ℕ → Cell → V
  column n oo xo = eqb n h
  column n oo oi = eqb n h
  column n oo xi = eqb n h₂
  column n xo xi = eqb n h
  column n oi xi = eqb n h
  column n oi ot = eqb n h₂
  column n oi xt = eqb n h₃
  column n xi xt = eqb n h₂
  column n ot xt = eqb n h
  column _ _ _ = false

  run : ∀ {n} → Raw n → V → V
  run nul v = zv
  run (sq zero) v = v
  run (sq (suc n)) v = extend (column (suc n)) v
  run (add x y) v = run x v +v run y v
  run (mul x y) v = run x (run y v)

  private
    linear : ∀ {n} (x : Raw n) u v → run x (u +v v) ≡ run x u +v run x v
    linear nul u v = refl
    linear (sq zero) u v = refl
    linear (sq (suc n)) u v = ext+ (column (suc n)) u v
    linear (add x y) u v = cong₂ _+v_ (linear x u v) (linear y u v) ∙ funExt (λ k → shuffle (run x u k) (run x v k) (run y u k) (run y v k))
    linear (mul x y) u v = cong (run x) (linear y u v) ∙ linear x _ _

    preserves0 : ∀ {n} (x : Raw n) → run x zv ≡ zv
    preserves0 x = linear x zv zv ∙ funExt (λ k → xx (run x zv k))

    scalar : ∀ {n} (x : Raw n) s v → run x (scale s v) ≡ scale s (run x v)
    scalar x false v = preserves0 x
    scalar x true v = refl

    sum-map : ∀ {n} (x : Raw n) f → run x (sum6 f) ≡ sum6 (λ k → run x (f k))
    sum-map x f = linear x _ _ ∙ cong (run x (f oo) +v_) (linear x _ _ ∙ cong (run x (f xo) +v_) (linear x _ _ ∙ cong (run x (f oi) +v_) (linear x _ _ ∙ cong (run x (f xi) +v_) (linear x _ _))))

  run-add : ∀ {n} (x : Raw n) u v → run x (u +v v) ≡ run x u +v run x v
  run-add = linear

  columns : ∀ {n} (x : Raw n) v → run x v ≡ extend (λ k → run x (basis k)) v
  columns x v = cong (run x) (sym (ext-id v)) ∙ sum-map x (λ k → scale (v k) (basis k)) ∙ cong sum6 (funExt (λ k → scalar x (v k) (basis k)))

  -- Quotient descent needs only the Adem rows ON SIX BASIS VECTORS.
  -- All algebra and contextual edges are proved below.
  AdemRows : Type
  AdemRows = (a b : ℕ) → 0 < a → a < b + b → (k : Cell) → run (mul (sq a) (sq b)) (basis k) ≡ run (ademRhs a b) (basis k)

  module OnOp (rows : AdemRows) where
    private
      rc : ∀ {m n} (p : m ≡ n) (x : Raw m) → run (subst Raw p x) ≡ run x
      rc {m} = J (λ n p → (x : Raw m) → run (subst Raw p x) ≡ run x) (λ x → cong run (substRefl {B = Raw} x))
      respects : ∀ {n} {x y : Raw n} → Edge x y → (v : V) → run x v ≡ run y v
      respects (plusL e) v = cong (_+v _) (respects e v)
      respects (plusR {t = t} e) v = cong (run t v +v_) (respects e v)
      respects (multL e) v = respects e _
      respects (multR {t = t} e) v = cong (run t) (respects e v)
      respects (aAssoc x y t) v = funExt (λ k → ⊕-assoc (run x v k) (run y v k) (run t v k))
      respects (aComm x y) v = funExt (λ k → ⊕-comm (run x v k) (run y v k))
      respects (aUnit x) v = refl
      respects (char2 x) v = funExt (λ k → xx (run x v k))
      respects (mAssoc {h} {i} {j} x y t) v = funExt⁻ (rc (+-assoc h i j) (mul x (mul y t))) v
      respects (unitL x) v = refl
      respects (unitR {n} x) v = funExt⁻ (rc (+-zero n) (mul x (sq 0))) v
      respects (distL x y t) v = linear x _ _
      respects (distR x y t) v = refl
      respects (adem a b pos range) v = columns (mul (sq a) (sq b)) v ∙ cong (λ f → extend f v) (funExt (rows a b pos range)) ∙ sym (columns (ademRhs a b) v)

    action : ∀ {n} → Op n → V → V
    action = Q.rec (isSetΠ (λ _ → isSetΠ (λ _ → isSetBool))) run (λ _ _ e → funExt (respects e))

    entry : ∀ {n} → Op n → Cell → Cell → Bool
    entry x k l = action x (basis k) l

    -- The six cuts at oo,xo,oi,xi,ot,xt have right degrees
    -- 0,h,h,2h,3h,4h. In particular there are TWO degree-h cuts.
    six-term : ∀ {a b} (x : Op a) (y : Op b) → entry (x *A y) oo xt ≡ extend (λ k → action x (basis k)) (action y (basis oo)) xt
    six-term = Q.elimProp2 (λ _ _ → isSetBool _ _) (λ x y → funExt⁻ (columns x (run y (basis oo))) xt)
