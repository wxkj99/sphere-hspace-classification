{-# OPTIONS --safe #-}
module Hopf.MilnorDyadicFrobenius where

open import Cubical.Foundations.Prelude hiding (_◁_)
open import Cubical.Data.Nat using (ℕ; zero; suc; _+_; injSuc; znots; discreteℕ; +-assoc)
open import Cubical.Data.List.Base using (List; []; _∷_; _++_; length)
open import Cubical.Data.Bool using (Bool; false; true; _⊕_; _and_; and-zeroʳ; ⊕-assoc; ⊕-identityʳ)
open import Cubical.Relation.Nullary using (yes; no)
import Cubical.Data.Empty as E
open import Hopf.Dimensions using (pow2)
open import Hopf.MilnorDyadicTrajectories using (Step; source; cost; sumSteps; sumSteps-cong; sumSteps-zero; equal)
open import Hopf.MilnorDyadicDegrees using (source-length)
open import Hopf.MilnorForwardCoefficients using (backward; listEqual)
open import Hopf.MilnorDyadicSymmetry using (transition; transition-append; backward-swap-under)

private
  equal-suc : ∀ a c → equal (suc a) (suc c) ≡ equal a c
  equal-suc a c with discreteℕ a c | discreteℕ (suc a) (suc c)
  ... | yes _ | yes _ = refl
  ... | no _ | no _ = refl
  ... | yes p | no absent = E.rec (absent (cong suc p))
  ... | no absent | yes p = E.rec (absent (injSuc p))

  repeated : ∀ a b → a and (a and b) ≡ a and b
  repeated false b = refl
  repeated true b = refl
  cancel : ∀ a b → a ⊕ (a ⊕ b) ≡ b
  cancel false b = refl
  cancel true false = refl
  cancel true true = refl
  middle : ∀ a b c → (a ⊕ b) ⊕ (b ⊕ c) ≡ a ⊕ c
  middle a b c = sym (⊕-assoc a b (b ⊕ c)) ∙ cong (a ⊕_) (cancel b c)

  zero-base : ∀ ps qs → length ps ≡ length qs → ∀ a cs ds
    → listEqual (ps ++ suc a ∷ cs) (qs ++ 0 ∷ ds) ≡ false
  zero-base [] [] len a cs ds = refl
  zero-base [] (q ∷ qs) len a cs ds = E.rec (znots len)
  zero-base (p ∷ ps) [] len a cs ds = E.rec (znots (sym len))
  zero-base (p ∷ ps) (q ∷ qs) len a cs ds = cong (equal p q and_)
    (zero-base ps qs (injSuc len) a cs ds) ∙ and-zeroʳ (equal p q)

-- Dyadic trajectories never lower a positive initial height to zero,
-- including at any interior coordinate in a product.
no-zero : ∀ w ps qs → length ps ≡ length qs → ∀ a cs ds
  → backward w (ps ++ suc a ∷ cs) (qs ++ 0 ∷ ds) ≡ false
no-zero [] ps qs len a cs ds = zero-base ps qs len a cs ds
no-zero (r ∷ w) ps qs len a cs ds =
  transition-append qs (0 ∷ ds) (λ n es → equal r n and backward w (ps ++ suc a ∷ cs) es)
  ∙ sumSteps-zero qs _ (λ p → sumSteps-zero ds _ λ s →
    cong (equal r (cost p + cost s) and_)
      (no-zero w ps (source p) (len ∙ sym (source-length p)) a cs (source s))
    ∙ and-zeroʳ (equal r (cost p + cost s)))

private
  duplicate-base : ∀ ps qs → length ps ≡ length qs → ∀ a cs c ds
    → listEqual (ps ++ a ∷ a ∷ cs) (qs ++ c ∷ c ∷ ds)
      ≡ listEqual (ps ++ suc a ∷ cs) (qs ++ suc c ∷ ds)
  duplicate-base [] [] len a cs c ds = repeated (equal a c) (listEqual cs ds)
    ∙ sym (cong (_and listEqual cs ds) (equal-suc a c))
  duplicate-base [] (q ∷ qs) len a cs c ds = E.rec (znots len)
  duplicate-base (p ∷ ps) [] len a cs c ds = E.rec (znots (sym len))
  duplicate-base (p ∷ ps) (q ∷ qs) len a cs c ds = cong (equal p q and_)
    (duplicate-base ps qs (injSuc len) a cs c ds)

-- Frobenius on a diagonal pair. Mixed trajectories occur in exchanged
-- pairs and cancel over F₂; the two equal branches survive. This is the
-- pure coefficient identity behind ξ_c ↦ ξ_(c−1)² in the right action.
duplicate : ∀ w ps qs → length ps ≡ length qs → ∀ a cs c ds
  → backward w (ps ++ a ∷ a ∷ cs) (qs ++ c ∷ c ∷ ds)
    ≡ backward w (ps ++ suc a ∷ cs) (qs ++ suc c ∷ ds)
duplicate [] ps qs len a cs c ds = duplicate-base ps qs len a cs c ds
duplicate (r ∷ w) ps qs len a cs c ds =
  transition-append qs (c ∷ c ∷ ds) (λ n es → equal r n and backward w (ps ++ a ∷ a ∷ cs) es)
  ∙ sumSteps-cong qs _ _ (core c)
  ∙ sym (transition-append qs (suc c ∷ ds) (λ n es → equal r n and backward w (ps ++ suc a ∷ cs) es))
  where
  f g : Step qs → ℕ → List ℕ → Bool
  f p n es = equal r (cost p + n) and backward w (ps ++ a ∷ a ∷ cs) (source p ++ es)
  g p n es = equal r (cost p + n) and backward w (ps ++ suc a ∷ cs) (source p ++ es)

  core : ∀ c (p : Step qs) → transition (c ∷ c ∷ ds) (f p) ≡ transition (suc c ∷ ds) (g p)
  core zero p = sumSteps-cong ds _ _ (λ s → cong (equal r (cost p + cost s) and_)
      (duplicate w ps (source p) (len ∙ sym (source-length p)) a cs 0 (source s)))
    ∙ sym (cong (sumSteps ds (λ s → g p (cost s) (1 ∷ source s)) ⊕_) (sumSteps-zero ds _ λ s →
      cong (equal r (cost p + suc (cost s)) and_)
        (no-zero w ps (source p) (len ∙ sym (source-length p)) a cs (source s))
      ∙ and-zeroʳ (equal r (cost p + suc (cost s))))
      ∙ ⊕-identityʳ (sumSteps ds (λ s → g p (cost s) (1 ∷ source s))))
  core (suc c) p = cong₂ _⊕_
      (cong₂ _⊕_
        (sumSteps-cong ds _ _ (λ s → cong (equal r (cost p + cost s) and_)
          (duplicate w ps (source p) (len ∙ sym (source-length p)) a cs (suc c) (source s))))
        refl)
      (cong₂ _⊕_
        (sumSteps-cong ds _ _ (λ s → cong (equal r (cost p + (pow2 c + cost s)) and_)
          (sym (backward-swap-under w ps (source p) (len ∙ sym (source-length p))
            a a cs c (suc c) (source s)))))
        (sumSteps-cong ds _ _ (λ s → cong₂ _and_
          (cong (λ n → equal r (cost p + n)) (+-assoc (pow2 c) (pow2 c) (cost s)))
          (duplicate w ps (source p) (len ∙ sym (source-length p)) a cs c (source s)))))
    ∙ middle
      (sumSteps ds (λ s → g p (cost s) (suc (suc c) ∷ source s)))
      (sumSteps ds (λ s → f p (pow2 c + cost s) (suc c ∷ c ∷ source s)))
      (sumSteps ds (λ s → g p ((pow2 c + pow2 c) + cost s) (suc c ∷ source s)))
