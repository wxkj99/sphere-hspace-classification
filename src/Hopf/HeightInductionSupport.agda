{-# OPTIONS --safe #-}
module Hopf.HeightInductionSupport where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; +-assoc; +-comm; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; isSetBool; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.Dimensions using (pow2-positive)
open import Hopf.AdemPresentation
open import Hopf.HeightInductionPairing

private
  eq-miss : ∀ n d → ¬ n ≡ d → eqb n d ≡ false
  eq-miss n d miss with discreteℕ n d
  ... | no _ = refl
  ... | yes p = E.rec (miss p)
  scale-off : ∀ b v k → v k ≡ false → scale b v k ≡ false
  scale-off false v k off = refl
  scale-off true v k off = off

module Height (j : ℕ) where
  open At j
  top = h₂ + h₂
  weight : Cell → ℕ
  weight oo = 0
  weight xo = h
  weight oi = h
  weight xi = h₂
  weight ot = h₃
  weight xt = top

  private
    off : ∀ n d k l → weight l ≡ d + weight k → ¬ weight l ≡ n + weight k → eqb n d ≡ false
    off n d k l bal miss = eq-miss n d (λ p → miss (bal ∙ cong (_+ weight k) (sym p)))
    col-off : ∀ n k l → ¬ weight l ≡ n + weight k → column n k l ≡ false
    col-off n oo xo = off n h oo xo (sym (+-zero h))
    col-off n oo oi = off n h oo oi (sym (+-zero h))
    col-off n oo xi = off n h₂ oo xi (sym (+-zero h₂))
    col-off n xo xi = off n h xo xi refl
    col-off n oi xi = off n h oi xi refl
    col-off n oi ot = off n h₂ oi ot (+-comm h h₂)
    col-off n oi xt = off n h₃ oi xt (sym (+-assoc h h h₂) ∙ +-comm h h₃)
    col-off n xi xt = off n h₂ xi xt refl
    col-off n ot xt = off n h ot xt (sym (+-assoc h h h₂))
    -- Remaining transitions do not occur in a square.
    col-off n oo oo _ = refl
    col-off n oo ot _ = refl
    col-off n oo xt _ = refl
    col-off n xo oo _ = refl
    col-off n xo xo _ = refl
    col-off n xo oi _ = refl
    col-off n xo ot _ = refl
    col-off n xo xt _ = refl
    col-off n oi oo _ = refl
    col-off n oi xo _ = refl
    col-off n oi oi _ = refl
    col-off n xi oo _ = refl
    col-off n xi xo _ = refl
    col-off n xi oi _ = refl
    col-off n xi xi _ = refl
    col-off n xi ot _ = refl
    col-off n ot oo _ = refl
    col-off n ot xo _ = refl
    col-off n ot oi _ = refl
    col-off n ot xi _ = refl
    col-off n ot ot _ = refl
    col-off n xt oo _ = refl
    col-off n xt xo _ = refl
    col-off n xt oi _ = refl
    col-off n xt xi _ = refl
    col-off n xt ot _ = refl
    col-off n xt xt _ = refl

  Supported : ℕ → V → Type
  Supported d v = (k : Cell) → ¬ weight k ≡ d → v k ≡ false

  private
    basis-at : ∀ k → Supported (weight k) (basis k)
    basis-at oo oo bad = E.rec (bad refl)
    basis-at oo xo bad = refl
    basis-at oo oi bad = refl
    basis-at oo xi bad = refl
    basis-at oo ot bad = refl
    basis-at oo xt bad = refl
    basis-at xo oo bad = refl
    basis-at xo xo bad = E.rec (bad refl)
    basis-at xo oi bad = refl
    basis-at xo xi bad = refl
    basis-at xo ot bad = refl
    basis-at xo xt bad = refl
    basis-at oi oo bad = refl
    basis-at oi xo bad = refl
    basis-at oi oi bad = E.rec (bad refl)
    basis-at oi xi bad = refl
    basis-at oi ot bad = refl
    basis-at oi xt bad = refl
    basis-at xi oo bad = refl
    basis-at xi xo bad = refl
    basis-at xi oi bad = refl
    basis-at xi xi bad = E.rec (bad refl)
    basis-at xi ot bad = refl
    basis-at xi xt bad = refl
    basis-at ot oo bad = refl
    basis-at ot xo bad = refl
    basis-at ot oi bad = refl
    basis-at ot xi bad = refl
    basis-at ot ot bad = E.rec (bad refl)
    basis-at ot xt bad = refl
    basis-at xt oo bad = refl
    basis-at xt xo bad = refl
    basis-at xt oi bad = refl
    basis-at xt xi bad = refl
    basis-at xt ot bad = refl
    basis-at xt xt bad = E.rec (bad refl)

    extend-at : ∀ n d v → Supported d v → Supported (n + d) (extend (column n) v)
    extend-at n d v supp l miss = λ i → vanish oo i ⊕ (vanish xo i ⊕ (vanish oi i ⊕ (vanish xi i ⊕ (vanish ot i ⊕ vanish xt i))))
      where
      vanish : ∀ k → scale (v k) (column n k) l ≡ false
      vanish k with discreteℕ (weight k) d
      ... | yes p = scale-off (v k) (column n k) l (col-off n k l (λ e → miss (e ∙ cong (n +_) p)))
      ... | no ne = cong (λ b → scale b (column n k) l) (supp k ne)

  graded : ∀ {n} (x : Raw n) d v → Supported d v → Supported (n + d) (run x v)
  graded nul d v supp k miss = refl
  graded (sq zero) d v supp = supp
  graded (sq (suc n)) d v supp = extend-at (suc n) d v supp
  graded (add x y) d v supp k miss = cong₂ _⊕_ (graded x d v supp k miss) (graded y d v supp k miss)
  graded (mul {a} {b} x y) d v supp k miss = graded x (b + d) (run y v) (graded y d v supp) k (λ p → miss (p ∙ +-assoc a b d))

  private
    bounded : ∀ k → weight k ≤ top
    bounded oo = zero-≤
    bounded xo = ≤-trans ≤SumLeft (≤SumLeft {n = h₂} {k = h₂})
    bounded oi = bounded xo
    bounded xi = ≤SumLeft
    bounded ot = ≤-+ʳ (≤SumLeft {n = h} {k = h})
    bounded xt = ≤-refl

  high-zero : ∀ {n} → ¬ n ≤ top → (x : Raw n) (k : Cell) → run x (basis k) ≡ zv
  high-zero {n} high x k = funExt λ l → graded x (weight k) (basis k) (basis-at k) l
    (λ p → high (≤-trans (subst (n ≤_) (sym p) ≤SumLeft) (bounded l)))

  -- A genuinely finite certificate for a fixed height: a+b ≤ 4h and
  -- only 36 Boolean entries per row. All other rows vanish by grading.
  FiniteAdem : Type
  FiniteAdem = (a b : ℕ) → 0 < a → a < b + b → a + b ≤ top → (k l : Cell) → run (mul (sq a) (sq b)) (basis k) l ≡ run (ademRhs a b) (basis k) l

  complete : FiniteAdem → AdemRows
  complete cert a b pos range k with ≤Dec (a + b) top
  ... | yes p = funExt (cert a b pos range p k)
  ... | no ne = high-zero ne (mul (sq a) (sq b)) k ∙ sym (high-zero ne (ademRhs a b) k)

  -- Only the two degree-h cuts can contribute to the distinguished
  -- product. Its right factor reaches those two states with equal bits.
  private
    symmetric : ∀ {n} (x : Raw n) v → v xo ≡ v oi → run x v xo ≡ run x v oi
    symmetric nul v p = refl
    symmetric (sq zero) v p = p
    symmetric (sq (suc n)) v p = λ i → slot oo i ⊕ (slot xo i ⊕ (slot oi i ⊕ (slot xi i ⊕ (slot ot i ⊕ slot xt i))))
      where
      slot : ∀ k → scale (v k) (column (suc n) k) xo ≡ scale (v k) (column (suc n) k) oi
      slot k with v k
      ... | false = refl
      ... | true = same k
        where
        same : ∀ k → column (suc n) k xo ≡ column (suc n) k oi
        same oo = refl
        same xo = refl
        same oi = refl
        same xi = refl
        same ot = refl
        same xt = refl
    symmetric (add x y) v p = cong₂ _⊕_ (symmetric x v p) (symmetric y v p)
    symmetric (mul x y) v p = symmetric x (run y v) (symmetric y v p)

  module Certified (cert : FiniteAdem) where
    open OnOp (complete cert) public

    entry-off : ∀ {n} (x : Op n) k l → ¬ weight l ≡ n + weight k → entry x k l ≡ false
    entry-off {n} x k l miss = Q.elimProp (λ w → isSetBool (entry w k l) false) (λ t → graded t (weight k) (basis k) (basis-at k) l miss) x

    twin : (y : Op h) → entry y oo xo ≡ entry y oo oi
    twin = Q.elimProp (λ _ → isSetBool _ _) (λ t → symmetric t (basis oo) refl)

    -- Pairing with ξ₁^(3h)+ξ₂^h. The source states are respectively
    -- oi=(h,2h) and xo=(2h,h) before the terminal (2h,4h).
    gammaBit : Op h₃ → Bool
    gammaBit x = entry x xo xt ⊕ entry x oi xt

    isolate : (x : Op h₃) (y : Op h) → entry y oo xo ≡ true → entry (x *A y) oo xt ≡ gammaBit x
    isolate x y on = six-term x y ∙ (λ i → scale (at0 i) (action x (basis oo)) xt ⊕ (scale (on i) (action x (basis xo)) xt ⊕ (scale ((sym (twin y) ∙ on) i) (action x (basis oi)) xt ⊕ (scale (at2 i) (action x (basis xi)) xt ⊕ (scale (at3 i) (action x (basis ot)) xt ⊕ scale (at4 i) (action x (basis xt)) xt))))) ∙ cong (entry x xo xt ⊕_) (⊕-identityʳ (entry x oi xt))
      where
      lo : h < h₂
      lo = <-+-≤ (pow2-positive j) ≤-refl
      vanish : ∀ k → ¬ weight k ≡ h → entry y oo k ≡ false
      vanish k ne = entry-off y oo k (λ p → ne (p ∙ +-zero h))
      at0 = vanish oo (λ p → ¬-<-zero (subst (0 <_) (sym p) (pow2-positive j)))
      at2 = vanish xi (λ p → <-irrefl (subst (h <_) p lo))
      at3 = vanish ot (λ p → <-irrefl (subst (h <_) p (<≤-trans lo (≤SumRight {n = h₂} {k = h}))))
      at4 = vanish xt (λ p → <-irrefl (subst (h <_) p (<≤-trans lo (≤SumLeft {n = h₂} {k = h₂}))))
