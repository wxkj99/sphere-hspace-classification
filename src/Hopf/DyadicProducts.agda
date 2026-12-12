{-# OPTIONS --safe #-}
module Hopf.DyadicProducts where

open import Cubical.Foundations.Prelude hiding (empty)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_)
open import Cubical.Data.Nat.Order hiding (eq)
open import Cubical.Relation.Nullary using (¬_)
import Cubical.Data.Empty as E
import Cubical.HITs.PropositionalTruncation as PT
open import Hopf.Dimensions using (Power; pow2; pow2-positive)
open import Hopf.AdemPresentation using (Op; Sq; _*A_; _+A_; Products; empty; product; value)
open import Hopf.ExplicitRightIdeal using (Expansion; none; term; realize; expandSq)

private
  bound : ∀ n → n < pow2 n
  bound zero = ≤-refl
  bound (suc n) = ≤-+-≤ (pow2-positive n) (bound n)

  P : ∀ {n} → Op n → Type
  P {n} x = Σ[ ts ∈ Products n ] (x ≡ value ts)

  cons : ∀ {n} k b → 0 < b → (p : suc k + b ≡ n) → (w : Op (suc k)) → (v : Op n)
       → P v → P (subst Op p (w *A Sq b) +A v)
  cons k zero bad p w v tail = E.rec (¬-<-zero bad)
  cons k (suc s) pos p w v (ts , eq) = product p w (Sq (suc s)) ts , cong (subst Op p (w *A Sq (suc s)) +A_) eq

  -- If the left coefficient has degree zero, the TOTAL degree is a power
  -- of two. So at a non-power every single term has two positive factors.
  convert : ∀ {j d} → ¬ Power d → (e : Expansion j d) → P (realize e)
  convert np none = empty , refl
  convert np (term {zero} l h p w tail) = E.rec (np (l , sym p))
  convert np (term {suc k} l h p w tail) = cons k (pow2 l) (pow2-positive l) p w (realize tail) (convert np tail)

positive-expansion : (d : ℕ) → 0 < d → Σ[ e ∈ Expansion d d ] (Sq d ≡ realize e)
positive-expansion d pos = expandSq d d pos (bound d)

decomposable-Sq : (d : ℕ) → 2 ≤ d → ¬ Power d → PT.∥ P (Sq d) ∥₁
decomposable-Sq d large np = PT.∣ ts , (eq ∙ terms) ∣₁
  where
  e = positive-expansion d (≤-trans ≤-sucℕ large)
  eq = snd e
  decoded = convert np (fst e)
  ts = fst decoded
  terms = snd decoded
