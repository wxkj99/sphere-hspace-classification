{-# OPTIONS --safe #-}
module Hopf.BoundedKunnethWhitehead where

open import Cubical.Foundations.Prelude
open import Cubical.Foundations.Pointed
open import Cubical.Foundations.HLevels
open import Cubical.Foundations.Equiv
open import Cubical.Foundations.Equiv.Properties using (isEquivFromIsContr)
open import Cubical.Foundations.Isomorphism
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-zero)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Sum using (inl; inr)
open import Cubical.Homotopy.Connected
open import Cubical.Homotopy.Group.Base using (π; πHom; hLevΩ+)
open import Cubical.Homotopy.WhiteheadsLemma using (WhiteheadsLemma)
import Cubical.HITs.SetTruncation as ST
import Cubical.HITs.Truncation as Tr

private
  raise : ∀ {u v} {X : Type} → u ≤ v → isOfHLevel u X → isOfHLevel v X
  raise {X = X} (d , p) h = subst (λ n → isOfHLevel n X) p (isOfHLevelPlus d h)

  above : (n k : ℕ) (X : Pointed₀) → isOfHLevel n (typ X) → n ≤ suc k → isContr (π (suc k) X)
  above n k X truncated bound = ST.isContr→isContrSetTrunc
    (hLevΩ+ 0 (suc k) (subst (λ i → isOfHLevel i (typ X)) (sym (+-zero (suc k))) (raise bound truncated)))

-- Only a finite initial list of homotopy-group tests is requested.
-- All larger groups vanish by the displayed truncation bounds, and
-- connectivity transports the tests from the chosen basepoint.
finite-whitehead : (n : ℕ) (A B : Pointed₀)
  → isOfHLevel n (typ A) → isOfHLevel n (typ B)
  → isConnected 2 (typ A) → isConnected 2 (typ B)
  → (f : typ A → typ B)
  → ((k : ℕ) → k < n → isEquiv (πHom {A = A} {B = (typ B , f (pt A))} k (f , refl) .fst))
  → isEquiv f
finite-whitehead n A B ha hb ca cb f tests = WhiteheadsLemma ha hb f components groups
  where
  components : isEquiv (ST.map f)
  components = isEquivFromIsContr (ST.map f)
    (isOfHLevelRetractFromIso 0 Tr.setTruncTrunc2Iso ca)
    (isOfHLevelRetractFromIso 0 Tr.setTruncTrunc2Iso cb)
  at-base : ∀ k → isEquiv (πHom {A = A} {B = (typ B , f (pt A))} k (f , refl) .fst)
  at-base k with splitℕ-≤ (suc k) n
  ... | inl small = tests k small
  ... | inr large = isEquivFromIsContr _
    (above n k A ha (<-weaken large)) (above n k (typ B , f (pt A)) hb (<-weaken large))
  groups : ∀ x k → isEquiv (πHom {A = (typ A , x)} {B = (typ B , f x)} k (f , refl) .fst)
  groups x k = Tr.rec {n = 1} (isPropIsEquiv _) (λ p → subst
    (λ x → isEquiv (πHom {A = (typ A , x)} {B = (typ B , f x)} k (f , refl) .fst)) p (at-base k))
    (isConnectedPath 1 ca (pt A) x .fst)
