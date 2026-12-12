{-# OPTIONS --safe #-}
module Hopf.HeightInductionAction where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels using (isSetΠ; isPropΠ)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (Bool; true; false; _⊕_; isSetBool; ⊕-assoc; ⊕-comm; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (yes; no; ¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.SetQuotients as Q
open import Hopf.AdemPresentation
open import Hopf.Dimensions using (pow2-positive)
open import Hopf.HeightInductionPairing
import Hopf.HeightInductionSupport as Support

private
  same-bit : ∀ b → b ⊕ b ≡ false
  same-bit false = refl
  same-bit true = refl
  shuffle : ∀ a b c d → (a ⊕ b) ⊕ (c ⊕ d) ≡ (a ⊕ c) ⊕ (b ⊕ d)
  shuffle a b c d = sym (⊕-assoc a b _) ∙ cong (a ⊕_)
    (⊕-assoc b c d ∙ cong (_⊕ d) (⊕-comm b c) ∙ sym (⊕-assoc c b d)) ∙ ⊕-assoc a c _
  hit : ∀ n → eqb n n ≡ true
  hit n with discreteℕ n n
  ... | yes _ = refl
  ... | no bad = E.rec (bad refl)
  miss : ∀ n m → ¬ n ≡ m → eqb n m ≡ false
  miss n m apart with discreteℕ n m
  ... | no _ = refl
  ... | yes path = E.rec (apart path)
  lt-apart : ∀ {n m} → n < m → ¬ n ≡ m
  lt-apart below path = <-irrefl (subst (_< _) path below)

  extend-basis : ∀ col k → extend col (basis k) ≡ col k
  extend-basis col oo = funExt λ l → ⊕-identityʳ (col oo l)
  extend-basis col xo = funExt λ l → ⊕-identityʳ (col xo l)
  extend-basis col oi = funExt λ l → ⊕-identityʳ (col oi l)
  extend-basis col xi = funExt λ l → ⊕-identityʳ (col xi l)
  extend-basis col ot = funExt λ l → ⊕-identityʳ (col ot l)
  extend-basis col xt = refl

module Certified (j : ℕ) (cert : Support.Height.FiniteAdem j) where
  module R = Support.Height.Certified j cert
  module RawAction = At j
  open R public using (action; entry; gammaBit; entry-off)
  open RawAction using (h; h₂; h₃; column)

  action-cast : ∀ {d e} (p : d ≡ e) (a : Op d) (v : V) → action (subst Op p a) v ≡ action a v
  action-cast {d} = J (λ e p → (a : Op d) (v : V) → action (subst Op p a) v ≡ action a v)
    (λ a v → cong (λ b → action b v) (substRefl {B = Op} a))

  action-add : ∀ {d} (a b : Op d) (v : V) → action (a +A b) v ≡ action a v +v action b v
  action-add = Q.elimProp2 (λ _ _ → isPropΠ (λ _ → isSetΠ (λ _ → isSetBool) _ _)) (λ _ _ _ → refl)

  action-mul : ∀ {d e} (a : Op d) (b : Op e) (v : V) → action (a *A b) v ≡ action a (action b v)
  action-mul = Q.elimProp2 (λ _ _ → isPropΠ (λ _ → isSetΠ (λ _ → isSetBool) _ _)) (λ _ _ _ → refl)

  private
    raw-zero : ∀ {d} (a : Raw d) → RawAction.run a zv ≡ zv
    raw-zero nul = refl
    raw-zero (sq zero) = refl
    raw-zero (sq (suc n)) = refl
    raw-zero (add a b) = cong₂ _+v_ (raw-zero a) (raw-zero b)
    raw-zero (mul a b) = cong (RawAction.run a) (raw-zero b) ∙ raw-zero a

  action-zero : ∀ {d} (a : Op d) → action a zv ≡ zv
  action-zero = Q.elimProp (λ _ → isSetΠ (λ _ → isSetBool) _ _) raw-zero

  action-linear : ∀ {d} (a : Op d) u v → action a (u +v v) ≡ action a u +v action a v
  action-linear = Q.elimProp (λ _ → isPropΠ (λ _ → isPropΠ (λ _ → isSetΠ (λ _ → isSetBool) _ _)))
    RawAction.run-add

  square-basis : ∀ r → 0 < r → ∀ k → action (Sq r) (basis k) ≡ column r k
  square-basis zero positive k = E.rec (¬-<-zero positive)
  square-basis (suc r) positive k = extend-basis (column (suc r)) k

  -- Graded extension of gammaBit, retaining arithmetic casts explicitly.
  bit : ∀ {d} → Op d → Bool
  bit a = entry a xo xt ⊕ entry a oi xt

  bit-cast : ∀ {d e} (p : d ≡ e) (a : Op d) → bit (subst Op p a) ≡ bit a
  bit-cast p a = cong₂ _⊕_ (cong (λ v → v xt) (action-cast p a (basis xo)))
    (cong (λ v → v xt) (action-cast p a (basis oi)))

  bit-add : ∀ {d} (a b : Op d) → bit (a +A b) ≡ bit a ⊕ bit b
  bit-add a b = cong₂ _⊕_ (cong (λ v → v xt) (action-add a b (basis xo)))
      (cong (λ v → v xt) (action-add a b (basis oi)))
    ∙ shuffle (entry a xo xt) (entry b xo xt) (entry a oi xt) (entry b oi xt)

  bit-zero : ∀ d → bit (zeroOp {d}) ≡ false
  bit-zero d = refl

  private
    h<2h : h < h₂
    h<2h = ≤-+-≤ (pow2-positive j) ≤-refl
    h<3h : h < h₃
    h<3h = <≤-trans h<2h (≤SumRight {n = h₂} {k = h})
    h₂<3h : h₂ < h₃
    h₂<3h = <-+ʳ (pow2-positive j)

    column-low-xo : ∀ r → r < h → ∀ k → column r xo k ≡ false
    column-low-xo r below oo = refl
    column-low-xo r below xo = refl
    column-low-xo r below oi = refl
    column-low-xo r below xi = miss r h (lt-apart below)
    column-low-xo r below ot = refl
    column-low-xo r below xt = refl

    column-low-oi : ∀ r → r < h → ∀ k → column r oi k ≡ false
    column-low-oi r below oo = refl
    column-low-oi r below xo = refl
    column-low-oi r below oi = refl
    column-low-oi r below xi = miss r h (lt-apart below)
    column-low-oi r below ot = miss r h₂ (lt-apart (<-trans below h<2h))
    column-low-oi r below xt = miss r h₃ (lt-apart (<-trans below h<3h))

    middle-xo : action (Sq h) (basis xo) ≡ basis xi
    middle-xo = square-basis h (pow2-positive j) xo ∙ funExt fields
      where
      fields : ∀ k → column h xo k ≡ basis xi k
      fields oo = refl
      fields xo = refl
      fields oi = refl
      fields xi = hit h
      fields ot = refl
      fields xt = refl

    middle-oi : action (Sq h) (basis oi) ≡ basis xi
    middle-oi = square-basis h (pow2-positive j) oi ∙ funExt fields
      where
      fields : ∀ k → column h oi k ≡ basis xi k
      fields oo = refl
      fields xo = refl
      fields oi = refl
      fields xi = hit h
      fields ot = miss h h₂ (lt-apart h<2h)
      fields xt = miss h h₃ (lt-apart h<3h)

    upper-xo : action (Sq h₂) (basis xo) ≡ zv
    upper-xo = square-basis h₂ (pow2-positive (suc j)) xo ∙ funExt fields
      where
      fields : ∀ k → column h₂ xo k ≡ false
      fields oo = refl
      fields xo = refl
      fields oi = refl
      fields xi = miss h₂ h (λ p → lt-apart h<2h (sym p))
      fields ot = refl
      fields xt = refl

    upper-oi : action (Sq h₂) (basis oi) ≡ basis ot
    upper-oi = square-basis h₂ (pow2-positive (suc j)) oi ∙ funExt fields
      where
      fields : ∀ k → column h₂ oi k ≡ basis ot k
      fields oo = refl
      fields xo = refl
      fields oi = refl
      fields xi = miss h₂ h (λ p → lt-apart h<2h (sym p))
      fields ot = hit h₂
      fields xt = miss h₂ h₃ (lt-apart h₂<3h)

  bit-right-low : ∀ {d} r → 0 < r → r < h → (a : Op d) → bit (a *A Sq r) ≡ false
  bit-right-low r positive below a = cong₂ _⊕_ (from-xo a) (from-oi a)
    where
    from-xo : ∀ {d} (a : Op d) → entry (a *A Sq r) xo xt ≡ false
    from-xo a = cong (λ v → v xt) (action-mul a (Sq r) (basis xo)
      ∙ cong (action a) (square-basis r positive xo ∙ funExt (column-low-xo r below)) ∙ action-zero a)
    from-oi : ∀ {d} (a : Op d) → entry (a *A Sq r) oi xt ≡ false
    from-oi a = cong (λ v → v xt) (action-mul a (Sq r) (basis oi)
      ∙ cong (action a) (square-basis r positive oi ∙ funExt (column-low-oi r below)) ∙ action-zero a)

  bit-right-middle : ∀ {d} (a : Op d) → bit (a *A Sq h) ≡ false
  bit-right-middle a = cong₂ _⊕_
    (cong (λ v → v xt) (action-mul a (Sq h) (basis xo) ∙ cong (action a) middle-xo))
    (cong (λ v → v xt) (action-mul a (Sq h) (basis oi) ∙ cong (action a) middle-oi))
    ∙ same-bit (entry a xi xt)

  bit-right-upper : ∀ {d} (a : Op d) → bit (a *A Sq h₂) ≡ entry a ot xt
  bit-right-upper a = cong₂ _⊕_
    (cong (λ v → v xt) (action-mul a (Sq h₂) (basis xo) ∙ cong (action a) upper-xo ∙ action-zero a))
    (cong (λ v → v xt) (action-mul a (Sq h₂) (basis oi) ∙ cong (action a) upper-oi))

  -- The second stage of the polynomial calculation starts at ot.
  next : ∀ {d} → Op d → Bool
  next a = entry a ot xt

  next-cast : ∀ {d e} (p : d ≡ e) (a : Op d) → next (subst Op p a) ≡ next a
  next-cast p a = cong (λ v → v xt) (action-cast p a (basis ot))

  next-add : ∀ {d} (a b : Op d) → next (a +A b) ≡ next a ⊕ next b
  next-add a b = cong (λ v → v xt) (action-add a b (basis ot))

  next-zero : ∀ d → next (zeroOp {d}) ≡ false
  next-zero d = refl

  private
    column-low-ot : ∀ r → r < h → ∀ k → column r ot k ≡ false
    column-low-ot r below oo = refl
    column-low-ot r below xo = refl
    column-low-ot r below oi = refl
    column-low-ot r below xi = refl
    column-low-ot r below ot = refl
    column-low-ot r below xt = miss r h (lt-apart below)

  next-right-low : ∀ {d} r → 0 < r → r < h → (a : Op d) → next (a *A Sq r) ≡ false
  next-right-low r positive below a = cong (λ v → v xt)
    (action-mul a (Sq r) (basis ot)
      ∙ cong (action a) (square-basis r positive ot ∙ funExt (column-low-ot r below))
      ∙ action-zero a)

  next-unit-top : next (Sq 0 *A Sq h) ≡ true
  next-unit-top = cong (λ v → v xt) (action-mul (Sq 0) (Sq h) (basis ot)
    ∙ square-basis h (pow2-positive j) ot) ∙ hit h
