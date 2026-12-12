{-# OPTIONS --safe #-}
module Hopf.HeightPairingVanishing where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; +-zero; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; isSetBool; ⊕-identityʳ)
open import Cubical.Data.Sigma using (_×_)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2-positive; pow2-mono)
open import Hopf.HeightInductionPairing
import Hopf.HeightInductionSupport as Support
import Hopf.HeightInductionAction as Action
import Hopf.HeightPairingTotal as TotalAction

private
  scalar-off : ∀ b v k → v k ≡ false → scale b v k ≡ false
  scalar-off false v k p = refl
  scalar-off true v k p = p
  scalar-hit : ∀ b v k → v k ≡ true → scale b v k ≡ b
  scalar-hit false v k p = refl
  scalar-hit true v k p = p
  eq-hit : ∀ n → eqb n n ≡ true
  eq-hit n with discreteℕ n n
  ... | yes _ = refl
  ... | no absent = E.rec (absent refl)
  eq-miss : ∀ n m → ¬ (n ≡ m) → eqb n m ≡ false
  eq-miss n m apart with discreteℕ n m
  ... | yes p = E.rec (apart p)
  ... | no _ = refl

module Certified (j : ℕ) (large : 2 ≤ j) (cert : Support.Height.FiniteAdem j) where
  module A = Action.Certified j cert
  module T = TotalAction.Certified j cert
  module H = Support.Height j
  module RawAction = At j
  open RawAction using (h; h₂; h₃; column; run)

  private
    Closed : V → Type
    Closed v = (v oo ≡ false) × (v xo ≡ false) × (v oi ≡ false) × (v ot ≡ false)

    column-closed : ∀ n v → Closed v → Closed (extend (column n) v)
    column-closed n v (o , x , i , t) = collapse to-o , collapse to-x , collapse to-i , collapse to-t
      where
      collapse : ∀ {l} → (∀ k → scale (v k) (column n k) l ≡ false)
        → extend (column n) v l ≡ false
      collapse p a = p oo a ⊕ (p xo a ⊕ (p oi a ⊕ (p xi a ⊕ (p ot a ⊕ p xt a))))
      to-o : ∀ k → scale (v k) (column n k) oo ≡ false
      to-o oo = scalar-off (v oo) (column n oo) oo refl
      to-o xo = scalar-off (v xo) (column n xo) oo refl
      to-o oi = scalar-off (v oi) (column n oi) oo refl
      to-o xi = scalar-off (v xi) (column n xi) oo refl
      to-o ot = scalar-off (v ot) (column n ot) oo refl
      to-o xt = scalar-off (v xt) (column n xt) oo refl
      to-x : ∀ k → scale (v k) (column n k) xo ≡ false
      to-x oo = cong (λ b → scale b (column n oo) xo) o
      to-x xo = scalar-off (v xo) (column n xo) xo refl
      to-x oi = scalar-off (v oi) (column n oi) xo refl
      to-x xi = scalar-off (v xi) (column n xi) xo refl
      to-x ot = scalar-off (v ot) (column n ot) xo refl
      to-x xt = scalar-off (v xt) (column n xt) xo refl
      to-i : ∀ k → scale (v k) (column n k) oi ≡ false
      to-i oo = cong (λ b → scale b (column n oo) oi) o
      to-i xo = scalar-off (v xo) (column n xo) oi refl
      to-i oi = scalar-off (v oi) (column n oi) oi refl
      to-i xi = scalar-off (v xi) (column n xi) oi refl
      to-i ot = scalar-off (v ot) (column n ot) oi refl
      to-i xt = scalar-off (v xt) (column n xt) oi refl
      to-t : ∀ k → scale (v k) (column n k) ot ≡ false
      to-t oo = scalar-off (v oo) (column n oo) ot refl
      to-t xo = scalar-off (v xo) (column n xo) ot refl
      to-t oi = cong (λ b → scale b (column n oi) ot) i
      to-t xi = scalar-off (v xi) (column n xi) ot refl
      to-t ot = scalar-off (v ot) (column n ot) ot refl
      to-t xt = scalar-off (v xt) (column n xt) ot refl

    raw-closed : ∀ {n} (x : Raw n) v → Closed v → Closed (run x v)
    raw-closed nul v c = refl , refl , refl , refl
    raw-closed (sq zero) v c = c
    raw-closed (sq (suc n)) v c = column-closed (suc n) v c
    raw-closed (add x y) v c with raw-closed x v c | raw-closed y v c
    ... | a , b , c₁ , d | e , f , g , h₁ = cong₂ _⊕_ a e , cong₂ _⊕_ b f , cong₂ _⊕_ c₁ g , cong₂ _⊕_ d h₁
    raw-closed (mul x y) v c = raw-closed x (run y v) (raw-closed y v c)

  xi-to-ot : ∀ {n} (x : Op n) → A.entry x xi ot ≡ false
  xi-to-ot = Q.elimProp (λ _ → isSetBool _ _)
    (λ x → snd (snd (snd (raw-closed x (basis xi) (refl , refl , refl , refl)))))

  private
    h<2h : h < h₂
    h<2h = ≤-+-≤ (pow2-positive j) ≤-refl
    h<3h : h < h₃
    h<3h = <≤-trans h<2h (≤SumRight {n = h₂} {k = h})
    h₂<3h : h₂ < h₃
    h₂<3h = <-+ʳ (pow2-positive j)

  small-to-ot : ∀ {a} → 0 < a → a ≤ h → (x : Op a) (v : V) → A.action x v ot ≡ false
  small-to-ot {a} positive small x v = cong (λ w → w ot) (T.op-columns x v)
    ∙ (λ i → slot oo i ⊕ (slot xo i ⊕ (slot oi i ⊕ (slot xi i ⊕ (slot ot i ⊕ slot xt i)))))
    where
    above : ∀ k → h + H.weight k < h₃ → A.entry x k ot ≡ false
    above k below = A.entry-off x k ot (λ p → <-irrefl
      (subst (_< h₃) (sym p) (≤<-trans (≤-+ʳ small) below)))
    below : ∀ k → h₃ ≤ H.weight k → A.entry x k ot ≡ false
    below k high = A.entry-off x k ot (λ p → <-irrefl
      (subst (h₃ <_) (sym p) (≤<-trans high (<-+ʳ positive))))
    vanish : ∀ k → A.entry x k ot ≡ false
    vanish oo = above oo (subst (_< h₃) (sym (+-zero h)) h<3h)
    vanish xo = above xo h₂<3h
    vanish oi = above oi h₂<3h
    vanish xi = xi-to-ot x
    vanish ot = below ot ≤-refl
    vanish xt = below xt (≤-+ʳ (≤SumLeft {n = h} {k = h}))
    slot : ∀ k → scale (v k) (A.action x (basis k)) ot ≡ false
    slot k = scalar-off (v k) (A.action x (basis k)) ot (vanish k)

  square-columns : ∀ r → 0 < r → ∀ v → A.action (Sq r) v ≡ extend (column r) v
  square-columns r positive v = T.op-columns (Sq r) v
    ∙ cong (λ f → extend f v) (funExt (A.square-basis r positive))

  middle-terminal : ∀ v → A.action (Sq h) v xt ≡ v ot
  middle-terminal v = cong (λ w → w xt) (square-columns h (pow2-positive j) v)
    ∙ (λ i → at-oo i ⊕ (at-xo i ⊕ (at-oi i ⊕ (at-xi i ⊕ (at-ot i ⊕ at-xt i)))))
    ∙ ⊕-identityʳ (v ot)
    where
    at-oo = scalar-off (v oo) (column h oo) xt refl
    at-xo = scalar-off (v xo) (column h xo) xt refl
    at-oi = scalar-off (v oi) (column h oi) xt (eq-miss h h₃ (λ p → <-irrefl (subst (h <_) (sym p) h<3h)))
    at-xi = scalar-off (v xi) (column h xi) xt (eq-miss h h₂ (λ p → <-irrefl (subst (h <_) (sym p) h<2h)))
    at-xt = scalar-off (v xt) (column h xt) xt refl
    at-ot = scalar-hit (v ot) (column h ot) xt (eq-hit h)

  one-zero : ∀ v → A.action (Sq 1) v ≡ zv
  one-zero v = square-columns 1 ≤-refl v ∙ funExt λ l →
    λ i → slot oo l i ⊕ (slot xo l i ⊕ (slot oi l i ⊕ (slot xi l i ⊕ (slot ot l i ⊕ slot xt l i))))
    where
    small : 1 < h
    small = ≤-trans (≤-suc (≤-suc ≤-refl)) (pow2-mono large)
    low = eq-miss 1 h (λ p → <-irrefl (subst (1 <_) (sym p) small))
    mid = eq-miss 1 h₂ (λ p → <-irrefl (subst (1 <_) (sym p) (<-trans small h<2h)))
    high = eq-miss 1 h₃ (λ p → <-irrefl (subst (1 <_) (sym p) (<-trans small h<3h)))
    col : ∀ k l → column 1 k l ≡ false
    col oo xo = low
    col oo oi = low
    col oo xi = mid
    col xo xi = low
    col oi xi = low
    col oi ot = mid
    col oi xt = high
    col xi xt = mid
    col ot xt = low
    col oo oo = refl
    col oo ot = refl
    col oo xt = refl
    col xo oo = refl
    col xo xo = refl
    col xo oi = refl
    col xo ot = refl
    col xo xt = refl
    col oi oo = refl
    col oi xo = refl
    col oi oi = refl
    col xi oo = refl
    col xi xo = refl
    col xi oi = refl
    col xi xi = refl
    col xi ot = refl
    col ot oo = refl
    col ot xo = refl
    col ot oi = refl
    col ot xi = refl
    col ot ot = refl
    col xt oo = refl
    col xt xo = refl
    col xt oi = refl
    col xt xi = refl
    col xt ot = refl
    col xt xt = refl
    slot : ∀ k l → scale (v k) (column 1 k) l ≡ false
    slot k l = scalar-off (v k) (column 1 k) l (col k l)

  double-square : A.entry (Sq h₂ *A Sq h₂) oo xt ≡ true
  double-square = cong (λ v → v xt)
    (A.action-mul (Sq h₂) (Sq h₂) (basis oo)
      ∙ cong (A.action (Sq h₂)) (A.square-basis h₂ (pow2-positive (suc j)) oo ∙ funExt fields)
      ∙ A.square-basis h₂ (pow2-positive (suc j)) xi) ∙ eq-hit h₂
    where
    fields : ∀ k → column h₂ oo k ≡ basis xi k
    fields oo = refl
    fields xo = eq-miss h₂ h (λ p → <-irrefl (subst (h <_) p h<2h))
    fields oi = fields xo
    fields xi = eq-hit h₂
    fields ot = refl
    fields xt = refl
