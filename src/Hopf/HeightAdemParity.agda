{-# OPTIONS --safe #-}
module Hopf.HeightAdemParity where

open import Cubical.Foundations.Prelude
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; _∸_; doubleℕ; +-suc)
open import Cubical.Data.Nat.Order hiding (eq; lt)
open import Cubical.Data.Bool using (false)
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation using (choose₂)
open import Hopf.HeightCycleParity public using
  (choose-even-odd; choose-odd-even; double-injective; double-not-odd; split-parity)
import Hopf.SquareOneParity as C

double-add : ∀ a b → doubleℕ a + doubleℕ b ≡ doubleℕ (a + b)
double-add zero b = refl
double-add (suc a) b = cong (2 +_) (double-add a b)

double-sub : ∀ a b → doubleℕ a ∸ doubleℕ b ≡ doubleℕ (a ∸ b)
double-sub zero zero = refl
double-sub zero (suc b) = refl
double-sub (suc a) zero = refl
double-sub (suc a) (suc b) = double-sub a b

even-minus-odd : ∀ b u → u < b
  → doubleℕ b ∸ suc (doubleℕ u) ≡ suc (doubleℕ (b ∸ suc u))
even-minus-odd zero u impossible = E.rec (¬-<-zero impossible)
even-minus-odd (suc b) zero below = refl
even-minus-odd (suc b) (suc u) below = even-minus-odd b u (pred-≤-pred below)

odd-minus-even : ∀ a u → u ≤ a
  → suc (doubleℕ a) ∸ doubleℕ u ≡ suc (doubleℕ (a ∸ u))
odd-minus-even a zero below = refl
odd-minus-even zero (suc u) impossible = E.rec (¬-<-zero impossible)
odd-minus-even (suc a) (suc u) below = odd-minus-even a u (pred-≤-pred below)

double-mono : ∀ {a b} → a ≤ b → doubleℕ a ≤ doubleℕ b
double-mono {zero} below = zero-≤
double-mono {suc a} {zero} impossible = E.rec (¬-<-zero impossible)
double-mono {suc a} {suc b} below = suc-≤-suc (suc-≤-suc (double-mono (pred-≤-pred below)))

double-reflects : ∀ {a b} → doubleℕ a ≤ doubleℕ b → a ≤ b
double-reflects {zero} below = zero-≤
double-reflects {suc a} {zero} impossible = E.rec (¬-<-zero impossible)
double-reflects {suc a} {suc b} below = suc-≤-suc (double-reflects (pred-≤-pred (pred-≤-pred below)))

double-lt : ∀ {a b} → a < b → doubleℕ a < doubleℕ b
double-lt below = ≤-trans ≤-sucℕ (double-mono below)

double-reflects-lt : ∀ {a b} → doubleℕ a < doubleℕ b → a < b
double-reflects-lt {a} {b} below with splitℕ-≤ (suc a) b
... | inl found = found
... | inr excluded = E.rec (<-asym below (double-mono (pred-≤-pred excluded)))

below-right : ∀ a b u → a < b + b → u + u ≤ a → u < b
below-right a b u range bound with splitℕ-≤ (suc u) b
... | inl found = found
... | inr excluded = E.rec (<-asym range (≤-trans (≤-+-≤ (pred-≤-pred excluded) (pred-≤-pred excluded)) bound))

coefficient-in : ∀ a b u → u + u ≤ a
  → C.c a b u ≡ choose₂ (b ∸ suc u) (a ∸ (u + u))
coefficient-in a b u bound with ≤Dec (u + u) a
... | yes _ = refl
... | no bad = E.rec (bad bound)

-- On even squares only even right-hand indices survive. The remaining
-- coefficient is precisely the Adem coefficient at half the degree.
even-coefficient : ∀ a b u → a < b + b
  → C.c (doubleℕ a) (doubleℕ b) (doubleℕ u) ≡ C.c a b u
even-coefficient a b u range with splitℕ-≤ (u + u) a
... | inl bound = coefficient-in (doubleℕ a) (doubleℕ b) (doubleℕ u)
    (subst (_≤ doubleℕ a) (sym (double-add u u)) (double-mono bound))
  ∙ cong₂ choose₂ (even-minus-odd b u (below-right a b u range bound))
      (cong (doubleℕ a ∸_) (double-add u u) ∙ double-sub a (u + u))
  ∙ choose-odd-even (b ∸ suc u) (a ∸ (u + u))
  ∙ sym (coefficient-in a b u bound)
... | inr short = C.off (doubleℕ a) (doubleℕ b) (doubleℕ u)
    (subst (doubleℕ a <_) (sym (double-add u u)) (double-lt short))
  ∙ sym (C.off a b u short)

-- If both original indices are odd and the surviving right index is
-- even, the binomial row is even and its column odd, hence zero.
odd-coefficient : ∀ a b u
  → C.c (suc (doubleℕ a)) (suc (doubleℕ b)) (doubleℕ u) ≡ false
odd-coefficient a b u with splitℕ-≤ (u + u) a
... | inl bound = coefficient-in (suc (doubleℕ a)) (suc (doubleℕ b)) (doubleℕ u)
    (≤-suc (subst (_≤ doubleℕ a) (sym (double-add u u)) (double-mono bound)))
  ∙ cong₂ choose₂ (double-sub b u)
      (cong (suc (doubleℕ a) ∸_) (double-add u u) ∙ odd-minus-even a (u + u) bound)
  ∙ choose-even-odd (b ∸ u) (a ∸ (u + u))
... | inr short = C.off (suc (doubleℕ a)) (suc (doubleℕ b)) (doubleℕ u)
    (subst (suc (doubleℕ a) <_) (sym (double-add u u)) (double-mono short))
