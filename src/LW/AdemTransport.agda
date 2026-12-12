{-# OPTIONS --safe --lossy-unification #-}
module LW.AdemTransport where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Transport
open import Cubical.Data.Nat

private
  variable
    ℓ : Level

-- Transport bookkeeping is checked with abstract maps. In particular, its
-- elaboration does not unfold S or either concrete square operation.
opaque
  unary-subst : (A : ℕ → Type ℓ) (d : ℕ → ℕ)
    (F : (a : ℕ) → A a → A (d a)) (a b : ℕ) (p : a ≡ b)
    (r : d a ≡ d b) (y : A a)
    → subst A r (F a y) ≡ F b (subst A p y)
  unary-subst A d F a = J> λ r y →
    cong (λ r → subst A r (F a y)) (isSetℕ _ _ r refl)
    ∙ transportRefl (F a y)
    ∙ cong (F a) (sym (transportRefl y))

opaque
  normalize-commute : (A : ℕ → Type ℓ) (f g : ℕ → ℕ)
    (F : (a : ℕ) → A a → A (f a)) (G : (a : ℕ) → A a → A (g a))
    (n d e : ℕ) (p : f n ≡ d) (q : g n ≡ d)
    (r : f d ≡ e) (s : g d ≡ e)
    (t : g (f n) ≡ f (g n)) (y : A n)
    → F (g n) (G n y) ≡ subst A t (G (f n) (F n y))
    → subst A r (F d (subst A q (G n y)))
      ≡ subst A s (G d (subst A p (F n y)))
  normalize-commute A f g F G n d e p q r s t y master =
    sym left
    ∙ cong (subst A (cong f q ∙ r)) master
    ∙ sym (substComposite A t (cong f q ∙ r) (G (f n) (F n y)))
    ∙ cong (λ z → subst A z (G (f n) (F n y)))
        (isSetℕ _ _ (t ∙ (cong f q ∙ r)) (cong g p ∙ s))
    ∙ right
    where
    left : subst A (cong f q ∙ r) (F (g n) (G n y))
      ≡ subst A r (F d (subst A q (G n y)))
    left = substComposite A (cong f q) r (F (g n) (G n y))
      ∙ cong (subst A r) (unary-subst A f F (g n) d q (cong f q) (G n y))
    right : subst A (cong g p ∙ s) (G (f n) (F n y))
      ≡ subst A s (G d (subst A p (F n y)))
    right = substComposite A (cong g p) s (G (f n) (F n y))
      ∙ cong (subst A s) (unary-subst A g G (f n) d p (cong g p) (F n y))

