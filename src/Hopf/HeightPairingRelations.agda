{-# OPTIONS --safe #-}
module Hopf.HeightPairingRelations where

open import Cubical.Foundations.Prelude hiding (J)
open import Cubical.Data.Nat using (ℕ; suc; _+_; +-comm; +-assoc; inj-+m; discreteℕ)
open import Cubical.Data.Nat.Order
open import Cubical.Data.Bool using (false; _⊕_; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (Dec; yes; no)
import Cubical.Data.Empty as E
open import Hopf.AdemPresentation
open import Hopf.CycleModule
open import Hopf.Dimensions using (pow2; pow2-positive; pow2-mono)
open import Hopf.RelationDefinitions
open import Hopf.HeightCycleFold
open import Hopf.HeightInductionPairing using (Cell; oo; xo; basis)
import Hopf.RelationRows as Rows
import Hopf.HeightInductionSupport as Support
import Hopf.HeightInductionAction as Action
import Hopf.HeightPairingTotal as Pairing
import Hopf.HeightCycleFirst as First
import Hopf.SquareTwoTotal as T
open T using (embed)

scaled-first : ∀ k (Z : NormalizedFamily) (a : Coefficients k) (t : J k)
  e (s : e + 1 ≡ weight t)
  → First.first (scaled Z a t)
    ≡ embed (a t *A (fst (cycles Z (iOf t) (jOf t) (i≤j t) (gap t))) 0 zero-≤ e s)
scaled-first k Z a t e s = First.first-coordinate (scaled Z a t) H p ∙ at-first
  where
  H = pow2 (suc k)
  p = +-comm H 1
  v = fst (cycles Z (iOf t) (jOf t) (i≤j t) (gap t))
  at-first : embed (scaled Z a t 0 zero-≤ H p) ≡ embed (a t *A v 0 zero-≤ e s)
  at-first with ≤Dec 0 (jOf t) | ≤Dec 1 (weight t)
  ... | no absent | _ = E.rec (absent zero-≤)
  ... | yes _ | no absent = E.rec (absent (e , s))
  ... | yes bound | yes (d , q) = T.embed-cast
    (inj-+m {m = 1} (sym (+-assoc (bDegree k t) d 1)
      ∙ cong (bDegree k t +_) q ∙ balance k t ∙ sym p)) (a t *A v 0 bound d q)
    ∙ cong (λ z → embed (a t *A v 0 bound (fst z) (snd z))) (isProp≤ (d , q) (e , s))
    ∙ cong (λ b → embed (a t *A v 0 b e s)) (isProp≤ bound zero-≤)

module Certified (j : ℕ) (cert : Support.Height.FiniteAdem j) where
  module H = Action.Certified j cert
  module P = Pairing.Certified j cert
  module Fold = WithUnit false _⊕_ (λ _ → refl) ⊕-identityʳ

  prefix-entry : ∀ k q (bound : q ≤ k) Z (a : Coefficients k) src dst
    → P.entry (First.first (Rows.At.prefixSum Z k a q bound)) src dst
      ≡ fold≤ q _⊕_ (λ r p → fold≤ r _⊕_ (λ i u → pickJ k false
        (λ t → P.entry (First.first (scaled Z a t)) src dst) i r u (≤-trans p bound)))
  prefix-entry k q bound Z a src dst = cong (λ x → P.entry x src dst)
    (First.first-coordinate (Rows.At.prefixSum Z k a q bound) d p)
    ∙ prefix-map f zeroOp false _+A_ _⊕_ refl law k q bound g
    ∙ prefix-cong k q bound false _⊕_ _ _
      (λ t → sym (cong (λ x → P.entry x src dst) (First.first-coordinate (scaled Z a t) d p)))
    where
    d = pow2 (suc k)
    p = +-comm d 1
    f : Op d → Cubical.Data.Bool.Bool
    f x = H.entry x src dst
    law : ∀ x y → f (x +A y) ≡ f x ⊕ f y
    law x y = cong (λ v → v dst) (H.action-add x y (basis src))
    g : J k → Op d
    g t = scaled Z a t 0 zero-≤ d p

  scaled-low : ∀ k Z (a : Coefficients k) (t : J k)
    → 2 ≤ weight t → weight t ≤ pow2 j
    → P.entry (First.first (scaled Z a t)) oo xo ≡ false
  scaled-low k Z a t positive small = choose (≤Dec 1 (weight t))
    where
    choose : Dec (1 ≤ weight t) → P.entry (First.first (scaled Z a t)) oo xo ≡ false
    choose (no absent) = E.rec (absent (≤-trans (≤-suc ≤-refl) positive))
    choose (yes (e , s)) = cong (λ x → P.entry x oo xo) (scaled-first k Z a t e s)
      ∙ P.product-low-right
        (pred-≤-pred (subst (2 ≤_) (sym s ∙ +-comm e 1) positive))
        (subst (_≤ pow2 j) (sym s ∙ +-comm e 1) small)
        (a t) (fst (cycles Z (iOf t) (jOf t) (i≤j t) (gap t)) 0 zero-≤ e s) xo

  prefix-low : ∀ k q (bound : q ≤ k) Z (a : Coefficients k)
    → pow2 q + pow2 q ≤ pow2 j
    → P.entry (First.first (Rows.At.prefixSum Z k a q bound)) oo xo ≡ false
  prefix-low k q bound Z a small = prefix-entry k q bound Z a oo xo
    ∙ Fold.fold-zero q _ (λ r p → Fold.fold-zero r _ (cell r p))
    where
    cell : ∀ r p i u → pickJ k false
      (λ t → P.entry (First.first (scaled Z a t)) oo xo) i r u (≤-trans p bound) ≡ false
    cell r p i u with discreteℕ r (suc i)
    ... | yes _ = refl
    ... | no g = scaled-low k Z a (pairJ i r u (≤-trans p bound) g)
      (≤-+-≤ (pow2-positive i) (pow2-positive r))
      (≤-trans (≤-+-≤ (pow2-mono (≤-trans u p)) (pow2-mono p)) small)
